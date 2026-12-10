#!/usr/bin/env python3
"""HireTrust backend server: static files, portal REST API, and SMTP/outbox email delivery."""

from __future__ import annotations

import base64
import fcntl
import hashlib
import hmac
import html
import io
import json
import mimetypes
import os
import re
import secrets
import smtplib
import socket
import ssl
import sys
import threading
import time
import uuid
import xml.etree.ElementTree as ET
import zipfile
import zlib
from collections import Counter, deque
from contextlib import contextmanager
from datetime import datetime, timezone
from email.message import EmailMessage
from http import HTTPStatus
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qs, urlparse
from urllib.request import Request, urlopen

try:
    import psycopg as _psycopg
except ImportError:
    _psycopg = None

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
DB_PATH = DATA_DIR / "db.json"
OUTBOX_PATH = DATA_DIR / "email_outbox.json"
DATA_LOCK = threading.Lock()
OUTBOX_LOCK = threading.Lock()
RATE_LOCK = threading.Lock()
SESSIONS: dict[str, str] = {}
RESET_CODES: dict[str, tuple[str, int]] = {}
RATE_BUCKETS: dict[tuple[str, str], deque] = {}
LOGIN_FAILS: dict[str, tuple[int, int]] = {}
CONCURRENCY_SEM = threading.BoundedSemaphore(128)
PBKDF2_ITERS = 200_000
SESSION_TTL_SEC = 7 * 86400
MAX_LOGIN_FAILS = 5
LOCKOUT_SEC = 300
DAY_MS = 86_400_000
FINAL_STAGES = {"Selected", "Offer Letter Received", "Rejected", "Joined", "Withdrawn"}
PLAN_PRIORITY = {
    "Elite Candidate": 20,
    "Premium Candidate": 15,
    "Verified Candidate": 8,
    "Free Candidate": 0,
}
CANDIDATE_PLANS = {
    "Free Candidate": 0,
    "Verified Candidate": 499,
    "Premium Candidate": 999,
    "Elite Candidate": 1999,
}
COMPANY_PLANS = {
    "Startup Employer": 999,
    "Professional Employer": 2999,
    "Enterprise Employer": 7999,
    "Hiring Partner": 14999,
}
PLAN_META = {
    "Free Candidate": {"credits": 5, "maxApps": 5, "recommended": False, "permissions": "Standard search & up to 5 active applications"},
    "Verified Candidate": {"credits": 25, "maxApps": 15, "recommended": True, "permissions": "Verified badge, Recruiter Recommended pool & 15 apps"},
    "Premium Candidate": {"credits": 100, "maxApps": 30, "recommended": True, "permissions": "Priority AI ranking (+15), 30 apps & AI Resume"},
    "Elite Candidate": {"credits": 500, "maxApps": 9999, "recommended": True, "permissions": "Top AI ranking (+20), unlimited apps & priority AI"},
    "Startup Employer": {"credits": 25, "maxJobs": 5, "recommended": True, "permissions": "Up to 5 open jobs & AI job drafts"},
    "Professional Employer": {"credits": 100, "maxJobs": 15, "recommended": True, "permissions": "Up to 15 open jobs & candidate shortlisting"},
    "Enterprise Employer": {"credits": 300, "maxJobs": 50, "recommended": True, "permissions": "Up to 50 open jobs & featured company page"},
    "Hiring Partner": {"credits": 1000, "maxJobs": 9999, "recommended": True, "permissions": "Unlimited open jobs & full AI hiring suite"},
}
CREDIT_PACKS = {
    "pack_25": {"credits": 25, "amount": 299, "label": "+25 AI & Priority Credits"},
    "pack_100": {"credits": 100, "amount": 799, "label": "+100 AI & Priority Credits"},
}
CATEGORY_KEYWORDS = {
    "IT": ["engineering", "data & ai", "react", "python", "ml", "ai", "sql", "api", "software", "developer", "backend", "frontend"],
    "BF": ["finance", "banking", "risk", "audit", "accounting", "tax", "excel", "analytics"],
    "HC": ["healthcare", "clinical", "medical", "pharma", "nurse", "billing", "hospital", "operations"],
    "MK": ["marketing", "sales", "seo", "crm", "content", "growth", "brand"],
    "DS": ["design", "figma", "ux", "ui/ux", "visual", "product designer"],
    "FR": ["fresher", "intern", "graduate", "entry level"],
}


def ensure_credits(user: dict) -> int:
    if "credits" not in user or user.get("credits") is None:
        meta = PLAN_META.get(user.get("plan", ""), {})
        user["credits"] = int(meta.get("credits", 10))
    return int(user["credits"])


def consume_credit(user: dict, db: dict, cost: int = 1) -> bool:
    cur = ensure_credits(user)
    if cur < cost:
        return False
    user["credits"] = cur - cost
    save_db(db)
    return True


def matches_category(job: dict, cat: str) -> bool:
    code = (cat or "").strip().upper()
    if not code or code == "ALL":
        return True
    if code == "FR" and int(job.get("exp") or 0) <= 1:
        return True
    terms = CATEGORY_KEYWORDS.get(code)
    if not terms:
        return True
    hay = f"{job.get('title', '')} {job.get('dept', '')} {' '.join(job.get('skills', []))}".lower()
    return any(t in hay for t in terms)
JOB_FIELD_PHOTOS = [
    "images/job-software-ai.jpg",
    "images/job-data-analytics.jpg",
    "images/job-design-ux.jpg",
    "images/job-finance-biz.jpg",
    "images/job-healthcare.jpg",
    "images/job-marketing-sales.jpg",
]


def job_photo(job: dict, co: dict | None = None, idx: int = 0) -> str:
    explicit = str(job.get("photo") or "").strip()
    if explicit.startswith("images/job-"):
        return explicit
    text = f"{job.get('title', '')} {job.get('dept', '')} {' '.join(job.get('skills', []))}".lower()
    if any(k in text for k in ["health", "clinic", "medical", "pharma", "nurse", "billing", "hospital"]):
        return "images/job-healthcare.jpg"
    if any(k in text for k in ["design", "figma", "ux", "ui/ux", "visual", "wireframe"]):
        return "images/job-design-ux.jpg"
    if any(k in text for k in ["finance", "bank", "audit", "risk", "accounting", "tax"]):
        return "images/job-finance-biz.jpg"
    if any(k in text for k in ["marketing", "sales", "seo", "crm", "content", "growth", "brand"]):
        return "images/job-marketing-sales.jpg"
    if any(k in text for k in ["data analyst", "analytics", "bi", "tableau", "power bi", "scientist", "excel"]):
        return "images/job-data-analytics.jpg"
    if any(k in text for k in ["engineer", "developer", "react", "python", "java", "ml", "ai", "api", "software", "backend", "frontend", "stack"]):
        return "images/job-software-ai.jpg"
    return JOB_FIELD_PHOTOS[idx % len(JOB_FIELD_PHOTOS)]


def load_dotenv(env_path: Path) -> None:
    """Load simple KEY=VALUE pairs from .env without overriding existing env vars."""
    if not env_path.is_file():
        return
    for raw_line in env_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        key = key.strip()
        value = value.strip().strip('"').strip("'")
        if key and key not in os.environ:
            os.environ[key] = value


load_dotenv(BASE_DIR / ".env")


def utcnow_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def now_ms() -> int:
    return int(time.time() * 1000)


def uid() -> str:
    return uuid.uuid4().hex[:8]


def money_rs(amount: int | float) -> str:
    return f"Rs {int(amount):,}"


def hash_password(password: str) -> str:
    pw = str(password or "").strip()
    salt = secrets.token_bytes(16)
    dk = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), salt, PBKDF2_ITERS)
    return f"pbkdf2_sha256${PBKDF2_ITERS}${salt.hex()}${dk.hex()}"


def verify_password(password: str, stored: str) -> bool:
    pw = str(password or "").strip()
    st = str(stored or "").strip()
    if st.startswith("pbkdf2_sha256$"):
        try:
            _, iters_s, salt_hex, digest_hex = st.split("$", 3)
            dk = hashlib.pbkdf2_hmac("sha256", pw.encode("utf-8"), bytes.fromhex(salt_hex), int(iters_s))
            return hmac.compare_digest(dk.hex(), digest_hex)
        except Exception:
            return False
    return bool(st) and hmac.compare_digest(pw, st)


def _atomic_write_text(path: Path, text: str, mode: int = 0o600) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_p = path.with_name(f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    tmp_p.write_text(text, encoding="utf-8")
    try:
        os.chmod(tmp_p, mode)
    except OSError:
        pass
    os.replace(tmp_p, path)


@contextmanager
def _file_lock(name: str):
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    lock_path = DATA_DIR / f".{name}.lock"
    with open(lock_path, "a+") as lf:
        fcntl.flock(lf.fileno(), fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lf.fileno(), fcntl.LOCK_UN)


_CLOUD_LOCK = threading.Lock()
_CLOUD_SCHEMA_OK = False
_CLOUD_BOOTSTRAPPED = False
_CLOUD_CACHE: dict[str, str] = {}
_RESUME_EXISTS_CACHE: dict[str, bool] = {}


def _cloud_mode() -> str:
    db_url = (os.environ.get("DATABASE_URL") or "").strip()
    if db_url.startswith(("postgres://", "postgresql://")):
        if _psycopg is None:
            raise RuntimeError("DATABASE_URL is configured but psycopg is not installed. Run: pip install -r requirements.txt")
        return "postgres"
    t_url = (os.environ.get("TURSO_DATABASE_URL") or "").strip()
    t_tok = (os.environ.get("TURSO_AUTH_TOKEN") or "").strip()
    if t_url and t_tok:
        return "turso"
    return ""


def _turso_pipeline(statements: list[tuple[str, list]]) -> list[list[list[str | None]]]:
    t_url = (os.environ.get("TURSO_DATABASE_URL") or "").strip()
    t_tok = (os.environ.get("TURSO_AUTH_TOKEN") or "").strip()
    if t_url.startswith("libsql://"):
        http_url = "https://" + t_url[len("libsql://") :]
    elif t_url.startswith(("http://", "https://")):
        http_url = t_url
    else:
        http_url = "https://" + t_url
    endpoint = http_url.rstrip("/") + "/v2/pipeline"
    reqs = []
    for sql, args in statements:
        p_args = []
        for a in args:
            if isinstance(a, int):
                p_args.append({"type": "integer", "value": str(a)})
            else:
                p_args.append({"type": "text", "value": str(a)})
        reqs.append({"type": "execute", "stmt": {"sql": sql, "args": p_args}})
    reqs.append({"type": "close"})
    body = json.dumps({"requests": reqs}).encode("utf-8")
    req = Request(
        endpoint,
        data=body,
        headers={
            "Authorization": f"Bearer {t_tok}",
            "Content-Type": "application/json",
            "User-Agent": "HireTrust/1.0",
        },
        method="POST",
    )
    with urlopen(req, timeout=15) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    out: list[list[list[str | None]]] = []
    for item in data.get("results", [])[:-1]:
        if item.get("type") != "ok":
            raise RuntimeError(f"Turso query failed: {item}")
        rows = item.get("response", {}).get("result", {}).get("rows", [])
        parsed_rows = [[cell.get("value") if isinstance(cell, dict) else cell for cell in r] for r in rows]
        out.append(parsed_rows)
    return out


def _pg_exec(sql: str, params: tuple = (), fetch: bool = False) -> list[tuple]:
    db_url = (os.environ.get("DATABASE_URL") or "").strip()
    last_err: Exception | None = None
    for attempt in range(2):
        try:
            with _psycopg.connect(db_url, connect_timeout=12) as conn:
                with conn.cursor() as cur:
                    cur.execute(sql, params)
                    return cur.fetchall() if fetch else []
        except Exception as exc:
            last_err = exc
            if attempt == 0:
                time.sleep(0.35)
                continue
            raise
    if last_err:
        raise last_err
    return []


def _cloud_ensure_schema() -> None:
    global _CLOUD_SCHEMA_OK
    mode = _cloud_mode()
    if not mode or _CLOUD_SCHEMA_OK:
        return
    with _CLOUD_LOCK:
        if _CLOUD_SCHEMA_OK:
            return
        if mode == "postgres":
            _pg_exec(
                "CREATE TABLE IF NOT EXISTS hiretrust_store ("
                "k TEXT PRIMARY KEY, v TEXT NOT NULL, updated_at BIGINT NOT NULL)"
            )
        else:
            _turso_pipeline(
                [(
                    "CREATE TABLE IF NOT EXISTS hiretrust_store ("
                    "k TEXT PRIMARY KEY, v TEXT NOT NULL, updated_at INTEGER NOT NULL)",
                    [],
                )]
            )
        _CLOUD_SCHEMA_OK = True


def _cloud_get(key: str) -> str | None:
    mode = _cloud_mode()
    if not mode:
        return None
    _cloud_ensure_schema()
    if mode == "postgres":
        rows = _pg_exec("SELECT v FROM hiretrust_store WHERE k = %s", (key,), fetch=True)
        return str(rows[0][0]) if rows else None
    res = _turso_pipeline([("SELECT v FROM hiretrust_store WHERE k = ?", [key])])
    rows = res[0] if res else []
    return str(rows[0][0]) if rows and rows[0] and rows[0][0] is not None else None


def _cloud_set(key: str, val: str) -> None:
    mode = _cloud_mode()
    if not mode:
        return
    _cloud_ensure_schema()
    ts = now_ms()
    if mode == "postgres":
        _pg_exec(
            "INSERT INTO hiretrust_store (k, v, updated_at) VALUES (%s, %s, %s) "
            "ON CONFLICT (k) DO UPDATE SET v = EXCLUDED.v, updated_at = EXCLUDED.updated_at",
            (key, val, ts),
        )
    else:
        _turso_pipeline(
            [(
                "INSERT INTO hiretrust_store (k, v, updated_at) VALUES (?, ?, ?) "
                "ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at",
                [key, val, ts],
            )]
        )
    _CLOUD_CACHE[key] = val


def _cloud_list_prefix(prefix: str) -> list[tuple[str, str]]:
    mode = _cloud_mode()
    if not mode:
        return []
    _cloud_ensure_schema()
    like_pat = prefix + "%"
    if mode == "postgres":
        rows = _pg_exec("SELECT k, v FROM hiretrust_store WHERE k LIKE %s", (like_pat,), fetch=True)
        return [(str(r[0]), str(r[1])) for r in rows]
    res = _turso_pipeline([("SELECT k, v FROM hiretrust_store WHERE k LIKE ?", [like_pat])])
    rows = res[0] if res else []
    return [(str(r[0]), str(r[1])) for r in rows if len(r) >= 2 and r[0] is not None and r[1] is not None]


def sync_local_to_cloud(force: bool = False) -> dict:
    mode = _cloud_mode()
    if not mode:
        raise RuntimeError("No cloud database configured. Set DATABASE_URL or TURSO_DATABASE_URL + TURSO_AUTH_TOKEN.")
    _cloud_ensure_schema()
    local_db = None
    if DB_PATH.is_file():
        try:
            local_db = json.loads(DB_PATH.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            local_db = None
    if local_db is None:
        local_db = seed_db()
    _migrate_passwords(local_db)

    if force or _cloud_get("db") is None:
        _cloud_set("db", json.dumps(local_db))

    if (force or _cloud_get("outbox") is None) and OUTBOX_PATH.is_file():
        try:
            ob = json.loads(OUTBOX_PATH.read_text(encoding="utf-8"))
            if isinstance(ob, list):
                _cloud_set("outbox", json.dumps(ob[:500]))
        except (json.JSONDecodeError, OSError):
            pass

    rev_p = DATA_DIR / "revoked.json"
    if (force or _cloud_get("revoked") is None) and rev_p.is_file():
        try:
            rv = json.loads(rev_p.read_text(encoding="utf-8"))
            if isinstance(rv, dict):
                _cloud_set("revoked", json.dumps(rv))
        except (json.JSONDecodeError, OSError):
            pass

    sec_p = DATA_DIR / ".auth_secret"
    if (force or _cloud_get("auth_secret") is None) and sec_p.is_file():
        raw_sec = sec_p.read_text(encoding="utf-8").strip()
        if len(raw_sec) >= 32:
            _cloud_set("auth_secret", raw_sec)

    res_cnt = 0
    res_dir = DATA_DIR / "resumes"
    if res_dir.is_dir():
        for p in sorted(res_dir.iterdir()):
            if p.is_file():
                key = f"resume:{p.name}"
                if force or _cloud_get(key) is None:
                    _cloud_set(key, base64.b64encode(p.read_bytes()).decode("ascii"))
                _RESUME_EXISTS_CACHE[p.name] = True
                res_cnt += 1

    active_db = json.loads(_cloud_get("db") or json.dumps(local_db))
    return {
        "mode": mode,
        "users": len(active_db.get("users", [])),
        "jobs": len(active_db.get("jobs", [])),
        "apps": len(active_db.get("apps", [])),
        "resumes": res_cnt,
    }


def _cloud_bootstrap_once() -> None:
    global _CLOUD_BOOTSTRAPPED
    if _CLOUD_BOOTSTRAPPED or not _cloud_mode():
        return
    with _CLOUD_LOCK:
        if _CLOUD_BOOTSTRAPPED:
            return
        sync_local_to_cloud(force=False)
        res_dir = DATA_DIR / "resumes"
        for k, b64 in _cloud_list_prefix("resume:"):
            rel_name = k[len("resume:") :]
            if not rel_name or "/" in rel_name or "\\" in rel_name:
                continue
            target = res_dir / rel_name
            if not target.is_file():
                try:
                    res_dir.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(base64.b64decode(b64))
                except Exception:
                    pass
            _RESUME_EXISTS_CACHE[rel_name] = True
        _CLOUD_BOOTSTRAPPED = True


def _auth_secret() -> bytes:
    env_sec = os.environ.get("HIRETRUST_AUTH_SECRET", "").strip()
    if env_sec:
        return hashlib.sha256(env_sec.encode("utf-8")).digest()
    if _cloud_mode():
        cached = _CLOUD_CACHE.get("auth_secret")
        if cached and len(cached) >= 32:
            return bytes.fromhex(cached) if re.fullmatch(r"[0-9a-fA-F]+", cached) else hashlib.sha256(cached.encode()).digest()
        with DATA_LOCK:
            raw = _cloud_get("auth_secret")
            if raw and len(raw.strip()) >= 32:
                raw = raw.strip()
                _CLOUD_CACHE["auth_secret"] = raw
                return bytes.fromhex(raw) if re.fullmatch(r"[0-9a-fA-F]+", raw) else hashlib.sha256(raw.encode()).digest()
            sec_path = DATA_DIR / ".auth_secret"
            if sec_path.is_file():
                local_raw = sec_path.read_text(encoding="utf-8").strip()
                if len(local_raw) >= 32:
                    _cloud_set("auth_secret", local_raw)
                    return bytes.fromhex(local_raw) if re.fullmatch(r"[0-9a-fA-F]+", local_raw) else hashlib.sha256(local_raw.encode()).digest()
            new_hex = secrets.token_hex(32)
            _cloud_set("auth_secret", new_hex)
            return bytes.fromhex(new_hex)
    sec_path = DATA_DIR / ".auth_secret"
    with DATA_LOCK:
        if sec_path.is_file():
            raw = sec_path.read_text(encoding="utf-8").strip()
            if len(raw) >= 32:
                return bytes.fromhex(raw) if re.fullmatch(r"[0-9a-fA-F]+", raw) else hashlib.sha256(raw.encode()).digest()
        new_hex = secrets.token_hex(32)
        _atomic_write_text(sec_path, new_hex, 0o600)
        return bytes.fromhex(new_hex)


def _read_revoked() -> dict[str, int]:
    now_s = int(time.time())
    if _cloud_mode():
        try:
            raw = _cloud_get("revoked")
            if not raw:
                return {}
            data = json.loads(raw)
            return {k: int(v) for k, v in data.items() if int(v) > now_s} if isinstance(data, dict) else {}
        except Exception:
            return {}
    rev_path = DATA_DIR / "revoked.json"
    if not rev_path.is_file():
        return {}
    try:
        data = json.loads(rev_path.read_text(encoding="utf-8"))
        return {k: int(v) for k, v in data.items() if int(v) > now_s} if isinstance(data, dict) else {}
    except Exception:
        return {}


def create_session_token(user_id: str) -> str:
    exp = int(time.time()) + SESSION_TTL_SEC
    nonce = secrets.token_hex(8)
    msg = f"{user_id}.{exp}.{nonce}"
    sig = hmac.new(_auth_secret(), msg.encode("utf-8"), hashlib.sha256).hexdigest()
    return f"{msg}.{sig}"


def verify_session_token(token: str) -> str | None:
    if not token:
        return None
    if token in SESSIONS:
        return SESSIONS[token]
    parts = token.split(".")
    if len(parts) != 4:
        return None
    user_id, exp_s, nonce, sig = parts
    try:
        if int(exp_s) < int(time.time()):
            return None
    except ValueError:
        return None
    msg = f"{user_id}.{exp_s}.{nonce}"
    expected = hmac.new(_auth_secret(), msg.encode("utf-8"), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(sig, expected):
        return None
    if token in _read_revoked():
        return None
    return user_id


def revoke_session_token(token: str) -> None:
    if not token:
        return
    SESSIONS.pop(token, None)
    parts = token.split(".")
    exp = int(time.time()) + SESSION_TTL_SEC
    if len(parts) == 4:
        try:
            exp = int(parts[1])
        except ValueError:
            pass
    with DATA_LOCK:
        if _cloud_mode():
            rev = _read_revoked()
            rev[token] = exp
            _cloud_set("revoked", json.dumps(rev))
            return
        with _file_lock("revoked"):
            rev = _read_revoked()
            rev[token] = exp
            _atomic_write_text(DATA_DIR / "revoked.json", json.dumps(rev), 0o600)


def check_rate_limit(ip: str, bucket: str, limit: int, window_sec: int = 60) -> tuple[bool, int, int]:
    now_t = time.monotonic()
    cutoff = now_t - window_sec
    key = (ip or "unknown", bucket)
    with RATE_LOCK:
        q = RATE_BUCKETS.get(key)
        if q is None:
            q = deque()
            RATE_BUCKETS[key] = q
        while q and q[0] < cutoff:
            q.popleft()
        if len(q) >= limit:
            retry = max(1, int(window_sec - (now_t - q[0])))
            return False, 0, retry
        q.append(now_t)
        return True, max(0, limit - len(q)), 0


def safe_header_val(val: str) -> str:
    return re.sub(r"[\r\n\x00]+", " ", str(val or "")).strip()


ALLOWED_RESUME_EXTS = {".pdf", ".doc", ".docx", ".txt", ".rtf"}


def _validate_resume_upload(filename: str, raw_bytes: bytes) -> str | None:
    ext = Path(filename or "").suffix.lower()
    if ext not in ALLOWED_RESUME_EXTS:
        return "Only .pdf, .doc, .docx, .txt, or .rtf resume files are allowed."
    if len(raw_bytes) > 2_500_000:
        return "Resume file must be under 2.5 MB."
    if ext == ".pdf" and not raw_bytes.lstrip().startswith(b"%PDF"):
        return "Uploaded .pdf file header is invalid."
    if ext == ".docx" and not raw_bytes.startswith(b"PK"):
        return "Uploaded .docx file header is invalid."
    return None


def smtp_config() -> dict:
    host = os.environ.get("SMTP_HOST", "").strip()
    port = int(os.environ.get("SMTP_PORT", "587") or 587)
    user = os.environ.get("SMTP_USER", "").strip()
    password = os.environ.get("SMTP_PASS", "").strip()
    if host == "smtp.gmail.com" and " " in password:
        password = password.replace(" ", "")
    sender = os.environ.get("SMTP_FROM", "").strip() or user or "noreply@hiretrust.local"
    use_ssl = os.environ.get("SMTP_USE_SSL", "false").strip().lower() in {"1", "true", "yes"} or port == 465
    return {
        "host": host,
        "port": port,
        "user": user,
        "password": password,
        "from": sender,
        "use_ssl": use_ssl,
        "configured": bool(host and user and password),
    }


def save_smtp_env(host: str, port: int, user: str, password: str, sender: str, use_ssl: bool) -> None:
    if host == "smtp.gmail.com":
        password = password.replace(" ", "")
    updates = {
        "SMTP_HOST": host,
        "SMTP_PORT": str(port),
        "SMTP_USER": user,
        "SMTP_PASS": password,
        "SMTP_FROM": sender or user,
        "SMTP_USE_SSL": "true" if use_ssl else "false",
    }
    env_path = BASE_DIR / ".env"
    existing = {}
    if env_path.is_file():
        for raw_line in env_path.read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            if line and not line.startswith("#") and "=" in line:
                k, v = line.split("=", 1)
                existing[k.strip()] = v.strip()
    existing.update(updates)
    lines = [f"{k}={v}" for k, v in existing.items()]
    env_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        os.chmod(env_path, 0o600)
    except OSError:
        pass
    for k, v in updates.items():
        os.environ[k] = v


def seed_db() -> dict:
    ts = now_ms()
    users = [
        {
            "id": "a1",
            "role": "admin",
            "name": "Admin",
            "email": "admin@demo.com",
            "password": "demo1234",
            "plan": "Admin",
        },
        {
            "id": "r1",
            "role": "recruiter",
            "name": "Acme Tech",
            "email": "recruiter@demo.com",
            "password": "demo1234",
            "plan": "Enterprise Employer",
            "industry": "IT",
            "size": "201-500",
            "loc": "Hyderabad",
            "photo": "images/office-interior.jpg",
        },
        {
            "id": "r2",
            "role": "recruiter",
            "name": "Nimbus Labs",
            "email": "hr@nimbuslabs.in",
            "password": "demo1234",
            "plan": "Professional Employer",
            "industry": "Data & AI",
            "size": "51-200",
            "loc": "Remote",
            "photo": "images/hero-campus.jpg",
        },
        {
            "id": "r3",
            "role": "recruiter",
            "name": "Kiwi Pay",
            "email": "careers@kiwipat.in",
            "password": "demo1234",
            "plan": "Hiring Partner",
            "industry": "FinTech",
            "size": "201-500",
            "loc": "Bengaluru",
            "photo": "images/corporate-tower.jpg",
        },
        {
            "id": "r4",
            "role": "recruiter",
            "name": "Nova Foods",
            "email": "hr@nova.com",
            "password": "demo1234",
            "plan": "Startup Employer",
            "industry": "Consumer",
            "size": "11-50",
            "loc": "Mumbai",
            "photo": "images/corporate-tower.jpg",
        },
        {
            "id": "r5",
            "role": "recruiter",
            "name": "MedCore Health",
            "email": "talent@medcore.in",
            "password": "demo1234",
            "plan": "Professional Employer",
            "industry": "Healthcare",
            "size": "51-200",
            "loc": "Pune",
            "photo": "images/office-interior.jpg",
        },
        {
            "id": "r6",
            "role": "recruiter",
            "name": "Verve Commerce",
            "email": "jobs@vervecommerce.in",
            "password": "demo1234",
            "plan": "Enterprise Employer",
            "industry": "E-Commerce",
            "size": "201-500",
            "loc": "Gurugram",
            "photo": "images/hero-campus.jpg",
        },
        {
            "id": "c1",
            "role": "candidate",
            "name": "Riya Sharma",
            "email": "cand@demo.com",
            "password": "demo1234",
            "plan": "Verified Candidate",
            "skills": ["React", "JavaScript", "CSS", "SQL"],
            "exp": 2,
            "loc": "Hyderabad",
            "edu": "B.Tech in Computer Science",
            "sal": 800000,
            "avail": "Immediate",
            "notice": 15,
            "summary": "Frontend engineer focused on accessible React interfaces, design systems, and fast web apps.",
            "work": "Software Engineer at PixelGrid (2024–Present) — Built reusable React component library reducing page load time by 28%.",
            "projects": "HireFlow UI — Job board dashboard with live filtering and state sync (React, CSS Grid)",
            "certs": "Meta Front-End Developer Certificate",
            "langs": "English, Hindi, Telugu",
            "linkedin": "https://linkedin.com/in/riya-sharma-dev",
            "github": "https://github.com/riya-sharma",
            "portfolio": "https://riyasharma.dev",
            "resume": "Riya_Sharma_Resume.pdf",
        },
        {
            "id": "c2",
            "role": "candidate",
            "name": "Arjun Rao",
            "email": "arjun@demo.com",
            "password": "demo1234",
            "plan": "Free Candidate",
            "skills": ["Python", "ML", "SQL", "React"],
            "exp": 1,
            "loc": "Bengaluru",
            "edu": "M.Sc in Data Science",
            "sal": 600000,
            "avail": "1 month",
            "notice": 30,
            "summary": "Data & ML graduate experienced in Python predictive models, SQL analytics, and lightweight dashboards.",
            "work": "Data Science Intern at QuantWave (2025) — Built churn classification pipeline using scikit-learn and PostgreSQL.",
            "projects": "Resume Skill Scorer — NLP cosine-similarity matcher in Python & SQL",
            "certs": "DeepLearning.AI Machine Learning Specialization",
            "langs": "English, Kannada, Hindi",
            "linkedin": "https://linkedin.com/in/arjun-rao-ml",
            "github": "https://github.com/arjun-rao-ml",
            "portfolio": "",
            "resume": "Arjun_Rao_CV.pdf",
        },
        {
            "id": "c3",
            "role": "candidate",
            "name": "Meera Iyer",
            "email": "meera@demo.com",
            "password": "demo1234",
            "plan": "Elite Candidate",
            "skills": ["CRM", "Analytics", "Excel", "SEO"],
            "exp": 5,
            "loc": "Mumbai",
            "edu": "MBA in Marketing & Analytics",
            "sal": 1400000,
            "avail": "Immediate",
            "notice": 15,
            "summary": "Growth and revenue operations lead with 5 years scaling B2B acquisition funnels and CRM automation.",
            "work": "Growth Lead at CartScale (2022–Present) — Grew organic pipeline 2.4x and reduced CAC by 19%.",
            "projects": "Lifecycle Attribution Model — Multi-touch funnel reporting in Excel & SQL",
            "certs": "Google Analytics & HubSpot Revenue Ops Certified",
            "langs": "English, Hindi, Tamil",
            "linkedin": "https://linkedin.com/in/meera-iyer-growth",
            "github": "",
            "portfolio": "https://meeraiyer.in",
            "resume": "Meera_Iyer_Resume.pdf",
        },
        {
            "id": "c4",
            "role": "candidate",
            "name": "Priya Nair",
            "email": "priya@demo.com",
            "password": "demo1234",
            "plan": "Premium Candidate",
            "skills": ["React", "JavaScript", "CSS", "Figma"],
            "exp": 3,
            "loc": "Hyderabad",
            "edu": "B.E. in Information Technology",
            "sal": 1100000,
            "avail": "Immediate",
            "notice": 15,
            "summary": "UI/Frontend engineer bridging Figma prototypes and production React applications.",
            "work": "Frontend Developer at FinBridge (2023–Present) — Shipped checkout & KYC flows serving 400k+ monthly users.",
            "projects": "Design Token Studio — Synced Figma variables directly to CSS custom properties",
            "certs": "AWS Cloud Practitioner",
            "langs": "English, Malayalam, Hindi",
            "linkedin": "https://linkedin.com/in/priya-nair-ui",
            "github": "https://github.com/priya-nair",
            "portfolio": "https://priyanair.design",
            "resume": "Priya_Nair_Portfolio_CV.pdf",
        },
        {
            "id": "c5",
            "role": "candidate",
            "name": "Kabir Verma",
            "email": "kabir@demo.com",
            "password": "demo1234",
            "plan": "Premium Candidate",
            "skills": ["Python", "ML", "SQL", "Analytics"],
            "exp": 2,
            "loc": "Remote",
            "edu": "B.Tech in Artificial Intelligence",
            "sal": 950000,
            "avail": "15 days",
            "notice": 15,
            "summary": "Applied ML & backend Python developer building automated scoring pipelines and REST APIs.",
            "work": "ML Engineer at DataForge (2024–Present) — Deployed ranking & recommendation microservices in Python.",
            "projects": "Demand Forecaster — Time-series forecasting dashboard in Python & SQL",
            "certs": "TensorFlow Developer Certificate",
            "langs": "English, Hindi",
            "linkedin": "https://linkedin.com/in/kabir-verma-ai",
            "github": "https://github.com/kabir-verma",
            "portfolio": "",
            "resume": "Kabir_Verma_ML_Resume.pdf",
        },
    ]
    jobs = [
        {
            "id": "j1",
            "cid": "r1",
            "title": "React Developer",
            "dept": "Engineering",
            "skills": ["React", "JavaScript", "CSS"],
            "min": 600000,
            "max": 1000000,
            "loc": "Hyderabad",
            "type": "Full-time",
            "mode": "Hybrid",
            "exp": 2,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Build fast, accessible frontend web applications with React and TypeScript.",
            "created": ts - 2 * DAY_MS,
        },
        {
            "id": "j2",
            "cid": "r2",
            "title": "Data Analyst",
            "dept": "Data & AI",
            "skills": ["SQL", "Python", "Analytics"],
            "min": 500000,
            "max": 850000,
            "loc": "Remote",
            "type": "Full-time",
            "mode": "Remote",
            "exp": 0,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Turn product and business metrics into clear dashboards and actionable insights.",
            "created": ts - 3 * DAY_MS,
        },
        {
            "id": "j3",
            "cid": "r3",
            "title": "Product Designer",
            "dept": "Design",
            "skills": ["Figma", "UX Research"],
            "min": 800000,
            "max": 1400000,
            "loc": "Bengaluru",
            "type": "Full-time",
            "mode": "Hybrid",
            "exp": 2,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Design end-to-end payment flows and merchant dashboards used by millions.",
            "created": ts - 1 * DAY_MS,
        },
        {
            "id": "j4",
            "cid": "r1",
            "title": "ML Engineer (Fresher)",
            "dept": "Data & AI",
            "skills": ["Python", "ML", "SQL"],
            "min": 550000,
            "max": 900000,
            "loc": "Remote",
            "type": "Full-time",
            "mode": "Remote",
            "exp": 0,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Train, evaluate, and ship practical machine learning models into production.",
            "created": ts - 4 * DAY_MS,
        },
        {
            "id": "j5",
            "cid": "r4",
            "title": "Growth Marketing Lead",
            "dept": "Marketing",
            "skills": ["SEO", "CRM", "Content"],
            "min": 900000,
            "max": 1500000,
            "loc": "Mumbai",
            "type": "Full-time",
            "mode": "Onsite",
            "exp": 3,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Own acquisition funnels, lifecycle campaigns, and retail brand partnerships.",
            "created": ts - 2 * DAY_MS,
        },
        {
            "id": "j6",
            "cid": "r5",
            "title": "Healthcare Operations Analyst",
            "dept": "Operations",
            "skills": ["Excel", "Analytics", "Billing"],
            "min": 450000,
            "max": 750000,
            "loc": "Pune",
            "type": "Full-time",
            "mode": "Hybrid",
            "exp": 1,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Streamline clinic scheduling, insurance billing, and reporting workflows.",
            "created": ts - 5 * DAY_MS,
        },
        {
            "id": "j7",
            "cid": "r6",
            "title": "Backend Python Engineer",
            "dept": "Engineering",
            "skills": ["Python", "SQL", "APIs"],
            "min": 1000000,
            "max": 1600000,
            "loc": "Gurugram",
            "type": "Full-time",
            "mode": "Hybrid",
            "exp": 3,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Build resilient checkout and inventory APIs for high-volume retail partners.",
            "created": ts - 1 * DAY_MS,
        },
        {
            "id": "j8",
            "cid": "r3",
            "title": "Risk & Finance Associate",
            "dept": "Finance",
            "skills": ["Excel", "Audit", "Analytics"],
            "min": 700000,
            "max": 1100000,
            "loc": "Bengaluru",
            "type": "Full-time",
            "mode": "Onsite",
            "exp": 2,
            "deposit": 2000,
            "buffer": 7,
            "status": "Open",
            "descr": "Monitor settlement risk, reconciliation audits, and compliance metrics.",
            "created": ts - 3 * DAY_MS,
        },
    ]
    apps = [
        {
            "id": "ap1",
            "jid": "j1",
            "cid": "c2",
            "stage": "Applied",
            "dep": "Held",
            "why": "",
            "proof": "",
            "iv": "",
            "offer": "",
            "t": ts - DAY_MS,
        }
    ]
    return {"users": users, "jobs": jobs, "apps": apps, "refundedTotal": 142000}


def _migrate_passwords(data: dict) -> bool:
    changed = False
    for u in data.get("users", []):
        pw = str(u.get("password") or "")
        if pw and not pw.startswith("pbkdf2_sha256$"):
            u["password"] = hash_password(pw)
            changed = True
    return changed


def load_db() -> dict:
    if _cloud_mode():
        _cloud_bootstrap_once()
        with DATA_LOCK:
            raw = _cloud_get("db")
            if raw:
                try:
                    data = json.loads(raw)
                    if _migrate_passwords(data):
                        _cloud_set("db", json.dumps(data))
                    return data
                except json.JSONDecodeError:
                    pass
            data = seed_db()
            _migrate_passwords(data)
            _cloud_set("db", json.dumps(data))
            return data
    with DATA_LOCK:
        with _file_lock("db"):
            if not DB_PATH.is_file():
                data = seed_db()
                _migrate_passwords(data)
                _atomic_write_text(DB_PATH, json.dumps(data, indent=2), 0o600)
                return data
            try:
                data = json.loads(DB_PATH.read_text(encoding="utf-8"))
                if _migrate_passwords(data):
                    _atomic_write_text(DB_PATH, json.dumps(data, indent=2), 0o600)
                return data
            except (json.JSONDecodeError, OSError):
                data = seed_db()
                _migrate_passwords(data)
                _atomic_write_text(DB_PATH, json.dumps(data, indent=2), 0o600)
                return data


def save_db(data: dict) -> None:
    if _cloud_mode():
        with DATA_LOCK:
            _cloud_set("db", json.dumps(data))
        return
    with DATA_LOCK:
        with _file_lock("db"):
            _atomic_write_text(DB_PATH, json.dumps(data, indent=2), 0o600)


def read_outbox() -> list[dict]:
    if _cloud_mode():
        with OUTBOX_LOCK:
            raw = _cloud_get("outbox")
            if not raw:
                return []
            try:
                items = json.loads(raw)
                return items if isinstance(items, list) else []
            except json.JSONDecodeError:
                return []
    with OUTBOX_LOCK:
        with _file_lock("outbox"):
            if not OUTBOX_PATH.is_file():
                return []
            try:
                items = json.loads(OUTBOX_PATH.read_text(encoding="utf-8"))
                return items if isinstance(items, list) else []
            except (json.JSONDecodeError, OSError):
                return []


def append_outbox(record: dict) -> None:
    if _cloud_mode():
        with OUTBOX_LOCK:
            items: list = []
            raw = _cloud_get("outbox")
            if raw:
                try:
                    loaded = json.loads(raw)
                    if isinstance(loaded, list):
                        items = loaded
                except json.JSONDecodeError:
                    items = []
            items.insert(0, record)
            _cloud_set("outbox", json.dumps(items[:500]))
        return
    with OUTBOX_LOCK:
        with _file_lock("outbox"):
            items = []
            if OUTBOX_PATH.is_file():
                try:
                    loaded = json.loads(OUTBOX_PATH.read_text(encoding="utf-8"))
                    if isinstance(loaded, list):
                        items = loaded
                except (json.JSONDecodeError, OSError):
                    items = []
            items.insert(0, record)
            _atomic_write_text(OUTBOX_PATH, json.dumps(items[:500], indent=2), 0o600)


def build_email_content(payload: dict) -> tuple[str, str, str]:
    event = (payload.get("event") or "application_update").strip()
    candidate = (payload.get("candidateName") or "Candidate").strip()
    company = (payload.get("companyName") or "Hiring Team").strip()
    job_title = (payload.get("jobTitle") or "the role").strip()
    stage = (payload.get("stage") or "").strip()
    interview_at = (payload.get("interviewAt") or "").strip()
    offer_details = (payload.get("offerDetails") or "").strip()
    custom_subject = (payload.get("subject") or "").strip()
    custom_body = (payload.get("body") or "").strip()

    if event == "shortlisted_interview":
        subject = custom_subject or f"Shortlisted for Interview: {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"Congratulations — your profile stood out in our screening review, and you have been shortlisted for the {job_title} position at {company}.\n"
            f"{('Confirmed Interview Slot: ' + interview_at + chr(10)) if interview_at else ''}"
            f"\nOur recruiting team will issue your confirmed interview schedule and joining link directly via email and your HireTrust Candidate Dashboard.\n\n"
            f"Best regards,\n{company} Recruiting Team"
        )
    elif event == "assessment_invited":
        subject = custom_subject or f"Assessment Invitation: {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"You have been moved to the Assessment stage for the {job_title} role at {company}.\n"
            f"{('Scheduled Date & Time: ' + interview_at + chr(10)) if interview_at else ''}"
            f"\nPlease check your HireTrust Candidate Dashboard and email for assessment instructions and next steps.\n\n"
            f"Best regards,\n{company} Recruiting Team"
        )
    elif event == "technical_interview":
        subject = custom_subject or f"Technical Interview Round: {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"We are pleased to invite you to the Technical Interview round for {job_title} at {company}.\n"
            f"Date & Time: {interview_at or 'Confirmed schedule will follow shortly'}\n\n"
            f"Track live updates anytime inside your HireTrust Candidate Dashboard.\n\n"
            f"Best regards,\n{company} Recruiting Team"
        )
    elif event == "hr_interview":
        subject = custom_subject or f"HR Interview Round: {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"Congratulations on advancing to the HR Interview round for {job_title} at {company}.\n"
            f"Date & Time: {interview_at or 'Confirmed schedule will follow shortly'}\n\n"
            f"You can view live updates anytime inside your HireTrust Candidate Dashboard.\n\n"
            f"Best regards,\n{company} Recruiting Team"
        )
    elif event == "candidate_selected":
        subject = custom_subject or f"Selected for {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"Congratulations! You have been Selected for the {job_title} position at {company}.\n"
            f"\nOur HR team will send your official offer letter details shortly.\n\n"
            f"Best regards,\n{company} HR Team"
        )
    elif event == "interview_scheduled":
        subject = custom_subject or f"{(stage + ': ') if stage else 'Interview Confirmed: '}{job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"We are pleased to invite you to the {stage or 'interview'} stage for {job_title} at {company}.\n"
            f"Date & Time: {interview_at or 'Confirmed schedule will follow shortly'}\n\n"
            f"You can view the live status anytime inside your HireTrust Candidate Dashboard.\n\n"
            f"Best regards,\n{company} Recruiting Team"
        )
    elif event == "offer_letter_received":
        subject = custom_subject or f"Official Offer Letter: {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"Congratulations! Your official offer letter for {job_title} at {company} has been issued.\n"
            f"{('Offer Details: ' + offer_details + chr(10)) if offer_details else ''}"
            f"\nPlease review your offer details and next onboarding steps in your HireTrust Candidate Dashboard.\n\n"
            f"Welcome aboard,\n{company} HR Team"
        )
    else:
        subject = custom_subject or f"Application Update ({stage or 'Status'}): {job_title} at {company}"
        text_body = custom_body or (
            f"Hi {candidate},\n\n"
            f"Your application for {job_title} at {company} has been updated to: {stage or 'Updated'}.\n\n"
            f"Regards,\nHireTrust"
        )

    escaped_body = "<br>".join(html.escape(line) for line in text_body.splitlines())
    html_body = (
        "<!DOCTYPE html><html><body style=\"font-family:system-ui,-apple-system,sans-serif;background:#f4f7fb;padding:24px;color:#0f2742\">"
        "<div style=\"max-width:560px;margin:0 auto;background:#fff;border:1px solid #dbe3ee;border-radius:12px;overflow:hidden\">"
        "<div style=\"background:#0f2742;color:#fff;padding:16px 20px;font-weight:800;font-size:18px;border-bottom:3px solid #f5b82e\">Hire<span style=\"color:#f5b82e\">Trust</span></div>"
        f"<div style=\"padding:22px;line-height:1.55\"><h2 style=\"margin-top:0;font-size:18px;color:#1858d6\">{html.escape(subject)}</h2>"
        f"<p style=\"margin:0 0 12px\">{escaped_body}</p></div>"
        "<div style=\"padding:12px 20px;background:#f4f7fb;font-size:12px;color:#5b6b7f\">Sent automatically by HireTrust Recruitment Portal</div>"
        "</div></body></html>"
    )
    return subject, text_body, html_body


def _smtp_auth_and_send(client: smtplib.SMTP, user: str, password: str, msg: EmailMessage) -> None:
    """Authenticate cleanly with AUTH PLAIN (falls back to login) so 535 errors aren't masked."""
    try:
        client.ehlo()
        if client.has_extn("auth"):
            # Try AUTH PLAIN directly first; Gmail returns a clean 535 instead of dropping on a 2nd AUTH LOGIN retry.
            code, resp = client.docmd(
                "AUTH",
                "PLAIN " + base64.b64encode(f"\0{user}\0{password}".encode("utf-8")).decode("ascii"),
            )
            if code == 235:
                client.send_message(msg)
                return
            if code == 535:
                raise smtplib.SMTPAuthenticationError(code, resp)
            raise smtplib.SMTPResponseException(code, resp)
        client.login(user, password)
        client.send_message(msg)
    except smtplib.SMTPAuthenticationError:
        raise


def _deliver_smtp(cfg: dict, msg: EmailMessage) -> None:
    host = cfg["host"]
    port = cfg["port"]
    use_ssl = cfg["use_ssl"]
    attempts = [(port, use_ssl)]
    if host == "smtp.gmail.com" and port == 587:
        attempts.append((465, True))
    elif host == "smtp.gmail.com" and port == 465:
        attempts.append((587, False))

    last_exc: Exception | None = None
    for try_port, try_ssl in attempts:
        try:
            ctx = ssl.create_default_context()
            if try_ssl:
                with smtplib.SMTP_SSL(host, try_port, local_hostname="localhost", timeout=12, context=ctx) as client:
                    _smtp_auth_and_send(client, cfg["user"], cfg["password"], msg)
            else:
                with smtplib.SMTP(host, try_port, local_hostname="localhost", timeout=12) as client:
                    client.ehlo()
                    client.starttls(context=ctx)
                    _smtp_auth_and_send(client, cfg["user"], cfg["password"], msg)
            return
        except smtplib.SMTPAuthenticationError as exc:
            raise RuntimeError(
                f"Gmail rejected login (535) for {cfg['user']}. "
                "Create a 16-char Google App Password while signed into THAT exact Gmail account at myaccount.google.com/apppasswords."
            ) from exc
        except Exception as exc:
            last_exc = exc
            # Retry once with explicit IPv4 socket address in case IPv6 is dropped on local Wi-Fi
            try:
                v4 = socket.getaddrinfo(host, try_port, socket.AF_INET, socket.SOCK_STREAM)
                if v4:
                    ip4 = v4[0][4][0]
                    if try_ssl:
                        raw_sock = socket.create_connection((ip4, try_port), timeout=12)
                        tls_sock = ctx.wrap_socket(raw_sock, server_hostname=host)
                        client = smtplib.SMTP_SSL(local_hostname="localhost", timeout=12, context=ctx)
                        client.sock = tls_sock
                        client.file = tls_sock.makefile("rb")
                        code, resp = client.getreply()
                        if code != 220:
                            raise smtplib.SMTPConnectError(code, resp)
                    else:
                        client = smtplib.SMTP(local_hostname="localhost", timeout=12)
                        client.connect(ip4, try_port)
                        client.ehlo()
                        raw_sock = client.sock
                        client.docmd("STARTTLS")
                        client.sock = ctx.wrap_socket(raw_sock, server_hostname=host)
                        client.file = client.sock.makefile("rb")
                        client.ehlo_resp = None
                    try:
                        _smtp_auth_and_send(client, cfg["user"], cfg["password"], msg)
                        return
                    finally:
                        try:
                            client.quit()
                        except Exception:
                            pass
            except smtplib.SMTPAuthenticationError as auth_exc:
                raise RuntimeError(
                    f"Gmail rejected login (535) for {cfg['user']}. "
                    "Create a 16-char Google App Password while signed into THAT exact Gmail account at myaccount.google.com/apppasswords."
                ) from auth_exc
            except Exception as inner_exc:
                last_exc = inner_exc
    if last_exc is not None:
        raise last_exc


def send_email_record(payload: dict) -> tuple[int, dict]:
    to_addr = safe_header_val(payload.get("to") or "")
    if not to_addr or "@" not in to_addr:
        return HTTPStatus.BAD_REQUEST, {"ok": False, "error": "Valid recipient email (`to`) is required."}

    subject, text_body, html_body = build_email_content(payload)
    subject = safe_header_val(subject)
    cfg = smtp_config()
    delivery_status = "logged_outbox"
    error_detail = ""

    if cfg["configured"]:
        msg = EmailMessage()
        msg["Subject"] = subject
        msg["From"] = safe_header_val(cfg["from"])
        msg["To"] = to_addr
        msg.set_content(text_body)
        msg.add_alternative(html_body, subtype="html")
        try:
            _deliver_smtp(cfg, msg)
            delivery_status = "sent_smtp"
        except Exception as exc:
            delivery_status = "smtp_failed"
            raw_err = str(exc)
            if "only send testing emails to your own email address" in raw_err.lower():
                error_detail = (
                    "Resend Free Tier (onboarding@resend.dev) only delivers to your own Resend signup email. "
                    "Register/apply using that same email (or verify a domain on resend.com/domains)."
                )
            else:
                error_detail = raw_err

    record = {
        "id": uuid.uuid4().hex[:10],
        "to": to_addr,
        "from": cfg["from"] if cfg["configured"] else "outbox@hiretrust.local",
        "event": (payload.get("event") or "application_update").strip(),
        "stage": (payload.get("stage") or "").strip(),
        "jobTitle": (payload.get("jobTitle") or "").strip(),
        "companyId": (payload.get("companyId") or "").strip(),
        "companyName": (payload.get("companyName") or "").strip(),
        "candidateName": (payload.get("candidateName") or "").strip(),
        "subject": subject,
        "body": text_body,
        "status": delivery_status,
        "error": error_detail,
        "t": now_ms(),
        "createdAt": utcnow_iso(),
    }
    append_outbox(record)
    print(f"[HireTrust Email] to={to_addr} event={record['event']} status={delivery_status} subject={subject!r}")
    return HTTPStatus.OK, {
        "ok": True,
        "status": delivery_status,
        "smtpConfigured": cfg["configured"],
        "error": error_detail,
        "email": record,
    }


def match_score(cand: dict, job: dict) -> int:
    job_skills = [s.lower() for s in job.get("skills", [])]
    cand_skills = [s.lower() for s in cand.get("skills", [])]
    overlap = sum(1 for s in job_skills if s in cand_skills) / len(job_skills) if job_skills else 0
    cexp = float(cand.get("exp") or 0)
    jexp = float(job.get("exp") or 0)
    exp_score = 1.0 if cexp >= jexp else max(0.0, 1.0 - (jexp - cexp) / 4.0)
    return round(100 * (0.7 * overlap + 0.3 * exp_score))


def recommend_candidates_for_recruiter(db: dict, recruiter_id: str, job_id: str | None = None) -> list[dict]:
    open_jobs = [j for j in db["jobs"] if j["cid"] == recruiter_id and j["status"] == "Open"]
    if job_id:
        open_jobs = [j for j in open_jobs if j["id"] == job_id]
    if not open_jobs:
        return []

    recs = []
    for cand in db["users"]:
        if cand.get("role") != "candidate":
            continue
        plan = cand.get("plan", "Free Candidate")
        if plan == "Free Candidate":
            continue
        best_job = None
        best_skill = -1
        for job in open_jobs:
            sc = match_score(cand, job)
            if sc > best_skill:
                best_skill = sc
                best_job = job
        if not best_job:
            continue

        job_sk_lower = {s.lower() for s in best_job.get("skills", [])}
        matched_skills = [s for s in cand.get("skills", []) if s.lower() in job_sk_lower]
        plan = cand.get("plan", "Free Candidate")
        plan_boost = PLAN_PRIORITY.get(plan, 0)
        is_premium = plan in {"Premium Candidate", "Elite Candidate"}
        existing_app = next(
            (a for a in db["apps"] if a["cid"] == cand["id"] and a["jid"] == best_job["id"]),
            None,
        )
        recs.append(
            {
                "candidateId": cand["id"],
                "name": cand["name"],
                "email": cand["email"],
                "plan": plan,
                "isPremium": is_premium,
                "exp": cand.get("exp", 0),
                "loc": cand.get("loc", ""),
                "skills": cand.get("skills", []),
                "matchedSkills": matched_skills,
                "jobId": best_job["id"],
                "jobTitle": best_job["title"],
                "skillMatch": best_skill,
                "planBoost": plan_boost,
                "rankScore": best_skill + plan_boost,
                "appStage": existing_app["stage"] if existing_app else "",
            }
        )

    recs.sort(key=lambda r: (r["rankScore"], r["skillMatch"], r["isPremium"], r["exp"]), reverse=True)
    return recs


def generate_job_description(title: str, dept: str = "", skills: list[str] | None = None, exp: int = 0, mode: str = "Hybrid") -> str:
    sk_list = [s for s in (skills or []) if s] or ["Problem solving", "System design"]
    role_dept = dept or "Product & Engineering"
    bullets = "\n".join(f"- Hands-on experience with {s}" for s in sk_list[:6])
    return (
        f"About the Role\n"
        f"We are hiring a {title} ({mode}) in our {role_dept} team ({exp}+ years experience).\n\n"
        f"Key Responsibilities\n"
        f"- Build, test, and ship reliable {title.lower()} deliverables end to end\n"
        f"- Collaborate with cross-functional engineers, designers, and stakeholders\n"
        f"- Maintain high quality standards, clear documentation, and measurable outcomes\n\n"
        f"Required Skills\n{bullets}\n"
        f"- Clear written and verbal communication\n\n"
        f"Screening Questions\n"
        f"1. Describe a recent project where you used {sk_list[0]}.\n"
        f"2. What would you prioritize in your first 30 days in this role?"
    )


def build_ai_context(db: dict, me: dict | None) -> tuple[str, list[str]]:
    open_jobs = [j for j in db["jobs"] if j["status"] == "Open"]
    companies = [u["name"] for u in db["users"] if u.get("role") == "recruiter"]
    if not me:
        top_jobs = ", ".join(f"{j['title']} ({j['loc']}, Rs {j['deposit']} deposit)" for j in open_jobs[:5])
        ctx = (
            f"User is a guest visitor. Platform has {len(open_jobs)} open jobs across {len(companies)} companies ({', '.join(companies[:6])}). "
            f"Sample open jobs: {top_jobs}. "
            f"HireTrust uses refundable application deposits (Razorpay Test Mode) held in escrow and refunded automatically on rejection, "
            f"AI-verified valid withdrawal, job closure/freeze, onboarding, or 7-day employer silence."
        )
        prompts = [
            "How do refundable deposits work?",
            "Show me remote or fresher React/Python jobs",
            "How do Credits & Subscriptions differ?",
            "Explain Razorpay test cards for applying",
        ]
        return ctx, prompts

    if me["role"] == "candidate":
        ranked = sorted(
            [(match_score(me, j), j) for j in open_jobs],
            key=lambda x: x[0],
            reverse=True,
        )[:5]
        my_apps = [a for a in db["apps"] if a["cid"] == me["id"]]
        app_lines = []
        for a in my_apps[:8]:
            job = next((j for j in db["jobs"] if j["id"] == a["jid"]), None)
            if job:
                app_lines.append(f"{job['title']} [stage={a['stage']}, deposit={a['dep']} Rs {job['deposit']}]")
        rec_lines = [f"{j['title']} ({sc}% match, {j['loc']}, {j['mode']}, skills={','.join(j.get('skills', []))}, Rs {j['deposit']})" for sc, j in ranked]
        ctx = (
            f"Logged-in Candidate: {me['name']} ({me['email']}), Plan: {me['plan']}, Credits: {ensure_credits(me)}, "
            f"Education: {me.get('edu', 'Not specified')}, Exp: {me.get('exp', 0)} yrs, Location: {me.get('loc', '')}, "
            f"Skills: {', '.join(me.get('skills', [])) or 'None'}, Summary set: {bool(me.get('summary'))}, Work set: {bool(me.get('work'))}, Projects set: {bool(me.get('projects'))}. "
            f"Top matched jobs: {'; '.join(rec_lines) or 'None'}. "
            f"Current applications: {'; '.join(app_lines) or 'None yet'}."
        )
        prompts = [
            "Analyze my resume & tell me what is missing",
            "Which jobs match my skills best & what skills am I missing?",
            "Check my applications, deposits & refund status",
            "Give me interview prep questions for my top role",
        ]
        return ctx, prompts

    # Recruiter / Admin
    my_jobs = [j for j in db["jobs"] if j["cid"] == me["id"]]
    recs = recommend_candidates_for_recruiter(db, me["id"])[:6]
    rec_lines = [
        f"{r['name']} ({r['plan']}, {r['skillMatch']}% skill match for {r['jobTitle']}, skills: {', '.join(r['skills'])}, stage: {r['appStage'] or 'Not shortlisted'})"
        for r in recs
    ]
    my_apps = [a for a in db["apps"] if any(j["id"] == a["jid"] for j in my_jobs)]
    held = sum(next((j["deposit"] for j in my_jobs if j["id"] == a["jid"]), 0) for a in my_apps if a.get("dep") == "Held")
    ctx = (
        f"Logged-in Recruiter: {me['name']} ({me['email']}), Plan: {me['plan']}, Credits: {ensure_credits(me)}, Open jobs: {sum(1 for j in my_jobs if j['status'] == 'Open')}. "
        f"Top subscribed recommended candidates: {'; '.join(rec_lines) or 'Post a job first'}. "
        f"Total applicants: {len(my_apps)}, Total deposits held: Rs {held:,}."
    )
    prompts = [
        "Who are my top recommended candidates?",
        "Summarize my hiring pipeline & deposits",
        "Draft a job description for React Developer",
        "Check my SMTP email setup & delivery status",
    ]
    return ctx, prompts


def call_external_llm(system_prompt: str, user_msg: str, history: list[dict]) -> tuple[str | None, str]:
    gemini_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if gemini_key:
        model = os.environ.get("GEMINI_MODEL", "gemini-2.5-flash").strip() or "gemini-2.5-flash"
        url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:generateContent?key={gemini_key}"
        contents = []
        for turn in (history or [])[-6:]:
            role = "model" if turn.get("role") == "assistant" else "user"
            txt = (turn.get("text") or "").strip()
            if txt:
                contents.append({"role": role, "parts": [{"text": txt}]})
        contents.append({"role": "user", "parts": [{"text": user_msg}]})
        payload = {
            "systemInstruction": {"parts": [{"text": system_prompt}]},
            "contents": contents,
            "generationConfig": {"temperature": 0.4, "maxOutputTokens": 700},
        }
        try:
            req = Request(url, data=json.dumps(payload).encode("utf-8"), headers={"Content-Type": "application/json"}, method="POST")
            with urlopen(req, timeout=15) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                parts = data.get("candidates", [{}])[0].get("content", {}).get("parts", [])
                text = "".join(p.get("text", "") for p in parts).strip()
                if text:
                    return text, "gemini"
        except (HTTPError, URLError, TimeoutError, json.JSONDecodeError, KeyError, IndexError):
            pass

    groq_key = os.environ.get("GROQ_API_KEY", "").strip()
    if groq_key:
        model = os.environ.get("GROQ_MODEL", "llama-3.1-8b-instant").strip() or "llama-3.1-8b-instant"
        msgs = [{"role": "system", "content": system_prompt}]
        for turn in (history or [])[-6:]:
            txt = (turn.get("text") or "").strip()
            if txt:
                msgs.append({"role": "assistant" if turn.get("role") == "assistant" else "user", "content": txt})
        msgs.append({"role": "user", "content": user_msg})
        payload = {"model": model, "messages": msgs, "temperature": 0.4, "max_tokens": 700}
        try:
            req = Request(
                "https://api.groq.com/openai/v1/chat/completions",
                data=json.dumps(payload).encode("utf-8"),
                headers={"Content-Type": "application/json", "Authorization": f"Bearer {groq_key}"},
                method="POST",
            )
            with urlopen(req, timeout=15) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                text = data["choices"][0]["message"]["content"].strip()
                if text:
                    return text, "groq"
        except (HTTPError, URLError, TimeoutError, json.JSONDecodeError, KeyError, IndexError):
            pass

    return None, "built-in"


def _resume_audit_reply(db: dict, me: dict, open_jobs: list[dict]) -> str:
    checks = [
        ("Headline / Target Role", bool(str(me.get("headline") or "").strip())),
        ("Education", bool(str(me.get("edu") or "").strip() and me.get("edu") != "Not specified")),
        ("Core Skills", bool(me.get("skills"))),
        ("Professional Summary", len(str(me.get("summary") or "").strip()) > 20),
        ("Work Experience", bool(str(me.get("work") or "").strip())),
        ("Projects", bool(str(me.get("projects") or "").strip())),
        ("LinkedIn / GitHub", bool(me.get("linkedin") or me.get("github") or me.get("portfolio"))),
        ("Certifications / Languages", bool(me.get("certs") or me.get("langs"))),
    ]
    score = round(sum(1 for _, ok in checks if ok) * 100 / len(checks))
    missing = [lbl for lbl, ok in checks if not ok]
    my_sk = {s.lower() for s in me.get("skills", [])}
    demand = Counter()
    for j in open_jobs:
        for s in j.get("skills", []):
            if s.lower() not in my_sk:
                demand[s] += 1
    top_missing_sk = [f"{s} (in {cnt} open roles)" for s, cnt in demand.most_common(4)]
    lines = [
        f"Resume & Profile Audit for {me['name']} — {score}% complete:",
        "• Completed: " + (", ".join(lbl for lbl, ok in checks if ok) or "Basic details only"),
        "• Missing sections: " + (", ".join(missing) if missing else "None — your online resume is 100% complete!"),
    ]
    if top_missing_sk:
        lines.append("• Highest-impact skills to add/learn for current jobs: " + ", ".join(top_missing_sk))
    lines.append("Tip: Upload your PDF/DOCX/TXT resume in the Interactive Resume Builder to auto-fill all sections, or click 'Draft with AI (1 credit)'.")
    return "\n".join(lines)


def _skill_gap_for_job(me: dict, job: dict, company_name: str) -> str:
    sc = match_score(me, job)
    c_sk = {s.lower() for s in me.get("skills", [])}
    req = job.get("skills", [])
    have = [s for s in req if s.lower() in c_sk]
    miss = [s for s in req if s.lower() not in c_sk]
    exp_gap = max(0, int(job.get("exp", 0)) - int(me.get("exp", 0)))
    return (
        f"Skill-Gap Analysis for {job['title']} at {company_name} ({sc}% match):\n"
        f"• Matched skills: {', '.join(have) or 'None directly'}\n"
        f"• Missing skills: {', '.join(miss) or 'None — full skill match!'}\n"
        f"• Experience check: Role asks {job.get('exp', 0)}+ yrs; you have {me.get('exp', 0)} yrs"
        + (f" ({exp_gap} yr stretch — showcase strong Projects in your Resume Builder!)." if exp_gap else " (Meets requirement).")
        + f"\n• Terms: {job.get('loc')} · {job.get('mode')} · {money_rs(job.get('deposit', 0))} refundable escrow deposit."
    )


def local_ai_reply(db: dict, me: dict | None, message: str) -> str:
    q = message.lower().strip()
    open_jobs = [j for j in db["jobs"] if j["status"] == "Open"]

    # 1. Company lookup if user asks about a specific company on the platform
    for co in db["users"]:
        if co.get("role") == "recruiter" and len(co.get("name", "")) >= 2:
            if re.search(rf"\b{re.escape(co['name'].lower())}\b", q):
                co_jobs = [j for j in open_jobs if j["cid"] == co["id"]]
                if not co_jobs:
                    return f"{co['name']} ({co.get('industry', 'Employer')} · {co.get('loc', 'India')}) currently has 0 open jobs on HireTrust."
                lines = [f"{co['name']} ({co.get('industry', 'Employer')} · {co.get('size', '51-200')} · {co.get('loc', 'India')}) — {len(co_jobs)} open role(s):"]
                for j in co_jobs[:5]:
                    sc_txt = f" · {match_score(me, j)}% match" if me and me.get("role") == "candidate" else ""
                    lines.append(f"• {j['title']} ({j['loc']}, {j['mode']}, Deposit {money_rs(j['deposit'])}{sc_txt})")
                return "\n".join(lines)

    # 2. Razorpay / Payment Test Cases
    if any(w in q for w in ["razorpay", "card", "upi", "cvv", "payment", "pay ", "checkout"]):
        return (
            "Razorpay Test Mode Cards & UPI (simulated safely — Rs 0 real money charged):\n"
            "• Success Visa: 4111 1111 1111 1111 · Exp 12/30 · CVV 123\n"
            "• Success Mastercard: 5555 5555 5555 4444 · Success RuPay: 6070 9800 0000 0004\n"
            "• Success UPI: success@razorpay\n"
            "• Test Error Cases: Declined Card 4000 0000 0000 0002, Expired 01/20, Wrong CVV 000, or fail@razorpay."
        )

    # 3. Credits vs Subscription Plans explanation
    if any(w in q for w in ["credit", "credits", "difference", "pack", "billing", "plan", "upgrade", "premium", "elite", "verified"]):
        bal = f"Your live balance: {ensure_credits(me)} credits on {me['plan']} ({PLAN_META.get(me.get('plan', ''), {}).get('permissions', 'Standard access')}).\n\n" if me else ""
        return (
            f"{bal}Subscription Plans vs AI Credits:\n"
            "• Monthly Subscriptions (Free–Elite / Startup–Hiring Partner): Unlock account badges (Verified/Premium/Elite), AI candidate ranking priority (+8 to +20), Recruiter Recommended pool visibility, and max active applications/open jobs.\n"
            "• AI Credits Wallet (+25 for Rs 299 / +100 for Rs 799): Pay-as-you-go balance spent only when running AI generation tools (1 credit per AI Resume draft or AI Job Description draft). Searching, applying, and AI chat cost 0 credits."
        )

    # 4. SMTP / Live Email setup + live health diagnostics
    if any(w in q for w in ["smtp", "gmail", "brevo", "resend", "email not", "delivery"]):
        cfg = smtp_config()
        status_line = f"Current SMTP config: {cfg['host']}:{cfg['port']} as {cfg['from']}." if cfg["configured"] else "SMTP is not configured yet (currently running in Backend Outbox mode)."
        return (
            f"{status_line}\n\n"
            "Recommended setup for delivering to ANY candidate inbox:\n"
            "• Gmail: Host smtp.gmail.com, Port 465, Username/From = your Gmail, Password = 16-letter Google App Password (requires 2-Step Verification at myaccount.google.com/apppasswords).\n"
            "• Brevo: Host smtp-relay.brevo.com, Port 587 (300 emails/day free tier).\n"
            "• Note on Resend free tier: onboarding@resend.dev only delivers to your own Resend signup email unless you verify a custom domain."
        )

    # 5. Draft JD
    if any(w in q for w in ["draft", "job description", "jd", "write a job"]):
        title = "Software Engineer"
        for marker in ["for ", "about "]:
            if marker in q:
                title = message[q.index(marker) + len(marker):].strip().strip(".?!")[:50] or title
                break
        skills = [s.title() for s in ["react", "python", "sql", "node", "figma", "aws", "ml", "excel"] if s in q] or ["Python", "React", "SQL"]
        return generate_job_description(title, "Product & Engineering", skills, 2, "Hybrid")

    # 6. Candidate-specific deep intelligence
    if me and me["role"] == "candidate":
        # Check if asking specifically about a job title or skill gap
        for j in open_jobs:
            if j["title"].lower() in q:
                co = find_user(db, j["cid"])
                return _skill_gap_for_job(me, j, co["name"] if co else "Company")

        if any(w in q for w in ["resume", "cv", "profile", "missing section", "complete", "education", "improve", "builder"]):
            return _resume_audit_reply(db, me, open_jobs)

        if any(w in q for w in ["gap", "missing skill", "why", "fit"]):
            top_j = max(open_jobs, key=lambda j: match_score(me, j), default=None)
            if top_j:
                co = find_user(db, top_j["cid"])
                return _skill_gap_for_job(me, top_j, co["name"] if co else "Company")

        if any(w in q for w in ["deposit", "escrow", "refund", "ghost", "money", "withdraw"]):
            my_apps = [a for a in db["apps"] if a["cid"] == me["id"]]
            held_amt = sum(next((j["deposit"] for j in db["jobs"] if j["id"] == a["jid"]), 0) for a in my_apps if a.get("dep") == "Held")
            ref_amt = sum(app_refunded_amount(a, next((j["deposit"] for j in db["jobs"] if j["id"] == a["jid"]), 0)) for a in my_apps)
            return (
                f"Your Escrow & Deposit Summary:\n"
                f"• Currently Held in Escrow: {money_rs(held_amt)}\n"
                f"• Total Refunded to You: {money_rs(ref_amt)}\n\n"
                f"Refunds trigger automatically via AI Refund Check on genuine withdrawal reasons (e.g., accepted another offer, relocation, medical emergency), rejection, job freeze/closure, onboarding, or 7 days of employer silence."
            )

        if any(w in q for w in ["status", "application", "applied", "shortlist", "offer", "track"]):
            my_apps = [a for a in db["apps"] if a["cid"] == me["id"]]
            if not my_apps:
                return "You haven't applied to any roles yet. Ask me 'Which jobs match my skills best?' or filter jobs on the homepage."
            lines = [f"Your {len(my_apps)} Application(s):"]
            for a in my_apps[:8]:
                job = next((j for j in db["jobs"] if j["id"] == a["jid"]), None)
                if job:
                    iv = f" · Interview: {a['iv']}" if a.get("iv") else ""
                    lines.append(f"• {job['title']}: {a['stage']} ({a['dep']} {money_rs(job['deposit']) if a['dep'] != 'Waived' else ''}){iv}")
            return "\n".join(lines)

        if any(w in q for w in ["prep", "interview", "question", "tip"]):
            my_apps = [a for a in db["apps"] if a["cid"] == me["id"] and a.get("stage") in {"Shortlisted", "Assessment", "Technical Interview", "HR Interview"}]
            target_job = next((j for j in db["jobs"] if my_apps and j["id"] == my_apps[0]["jid"]), None)
            sk_list = (target_job.get("skills") if target_job else me.get("skills")) or ["Problem Solving", "SQL", "System Design"]
            role_txt = target_job["title"] if target_job else "your target roles"
            return (
                f"Tailored Interview Prep for {role_txt}:\n"
                f"1. Deep-dive topics: {', '.join(sk_list[:4])} — be ready to explain trade-offs, edge cases, and debugging steps from your real projects.\n"
                f"2. Likely technical prompt: Walk through architecture, state/data flow, and performance bottlenecks of your top project ({str(me.get('projects') or 'Resume Project')[:60]}).\n"
                f"3. Behavioral STAR prep: Prepare a conflict-resolution story and a tight-deadline delivery story.\n"
                f"4. Join 10 minutes early and confirm the slot listed in your Candidate Dashboard."
            )

        # Smart job filtering & ranking by query terms
        filtered = []
        tokens = [t for t in re.findall(r"[a-z0-9+.#]+", q) if len(t) >= 2 and t not in {"the", "for", "and", "with", "jobs", "job", "show", "me", "find", "best", "match", "what", "which", "skills", "my"}]
        for j in open_jobs:
            hay = f"{j['title']} {j['loc']} {j['mode']} {j.get('dept', '')} {' '.join(j.get('skills', []))}".lower()
            if "remote" in q and j["mode"].lower() != "remote":
                continue
            if "fresher" in q and int(j.get("exp", 0)) > 0:
                continue
            hit = sum(1 for t in tokens if t in hay)
            sc = match_score(me, j)
            filtered.append((hit, sc, j))
        filtered.sort(key=lambda x: (x[0] if tokens else 0, x[1]), reverse=True)
        top_list = filtered[:4]
        if not top_list:
            return "No open jobs matched that exact filter. Try removing 'remote' or 'fresher' or check All Available Jobs in your dashboard."
        lines = [f"Top open jobs matched to your query & skills ({', '.join(me.get('skills', [])) or 'General'}):"]
        for _, sc, j in top_list:
            co = find_user(db, j["cid"])
            c_sk = {s.lower() for s in me.get("skills", [])}
            miss = [s for s in j.get("skills", []) if s.lower() not in c_sk]
            miss_txt = f" · learn: {', '.join(miss[:2])}" if miss else " · full skill match!"
            lines.append(f"• {j['title']} at {co['name'] if co else 'Company'} — {sc}% match · {j['loc']} ({j['mode']}) · Deposit {money_rs(j['deposit'])}{miss_txt}")
        return "\n".join(lines)

    # 7. Recruiter / Admin intelligence
    if me and me["role"] == "recruiter":
        recs = recommend_candidates_for_recruiter(db, me["id"])
        my_jobs = [j for j in db["jobs"] if j["cid"] == me["id"]]
        my_apps = [a for a in db["apps"] if any(j["id"] == a["jid"] for j in my_jobs)]
        if any(w in q for w in ["recommend", "candidate", "top", "shortlist", "talent", "who", "best"]):
            if not recs:
                return "Publish an open job first (or wait for Verified/Premium/Elite candidates to match). Free-tier candidates appear only in Search, not Recommended."
            lines = ["Top Recommended Subscribed Candidates (Skill Match + Plan Priority):"]
            for i, r in enumerate(recs[:6], 1):
                sk = ", ".join(r["matchedSkills"]) or "Cross-functional fit"
                lines.append(f"{i}. {r['name']} ({r['plan']}) — {r['skillMatch']}% match for {r['jobTitle']} · matched: {sk} · stage: {r['appStage'] or 'Not shortlisted'}")
            lines.append("\nTip: Use 'Shortlist & Send Mail' or search the full directory above the Recommended grid.")
            return "\n".join(lines)

        stage_counts = Counter(a.get("stage", "Applied") for a in my_apps)
        held = sum(next((j["deposit"] for j in my_jobs if j["id"] == a["jid"]), 0) for a in my_apps if a.get("dep") == "Held")
        ref = sum(app_refunded_amount(a, next((j["deposit"] for j in my_jobs if j["id"] == a["jid"]), 0)) for a in my_apps)
        funnel = ", ".join(f"{st}: {cnt}" for st, cnt in stage_counts.most_common()) or "No applicants yet"
        return (
            f"Recruitment Pipeline Intelligence for {me['name']}:\n"
            f"• Open roles: {sum(1 for j in my_jobs if j['status'] == 'Open')} / {len(my_jobs)} total (AI Credits left: {ensure_credits(me)})\n"
            f"• Applicant Funnel ({len(my_apps)} total): {funnel}\n"
            f"• Escrow Summary: {money_rs(held)} held · {money_rs(ref)} refunded\n"
            f"Ask me 'Who are my top recommended candidates?', 'Draft a job description for Data Analyst', or 'Check SMTP setup'."
        )

    # 8. Guest smart search & help
    if any(w in q for w in ["remote", "fresher", "job", "open", "search", "react", "python", "data", "design", "health", "finance", "salary"]):
        tokens = [t for t in re.findall(r"[a-z0-9+.#]+", q) if len(t) >= 2 and t not in {"the", "for", "and", "with", "jobs", "job", "show", "me", "find", "open"}]
        matches = []
        for j in open_jobs:
            hay = f"{j['title']} {j['loc']} {j['mode']} {j.get('dept', '')} {' '.join(j.get('skills', []))}".lower()
            if "remote" in q and j["mode"].lower() != "remote":
                continue
            if "fresher" in q and int(j.get("exp", 0)) > 0:
                continue
            hit = sum(1 for t in tokens if t in hay)
            matches.append((hit, j))
        matches.sort(key=lambda x: x[0], reverse=True)
        lines = ["Matching Open Roles on HireTrust:"]
        for _, j in matches[:5]:
            co = find_user(db, j["cid"])
            lines.append(f"• {j['title']} at {co['name'] if co else 'Company'} ({j['loc']}, {j['mode']}, {round(j['min']/100000)}-{round(j['max']/100000)} LPA, Deposit {money_rs(j['deposit'])})")
        return "\n".join(lines)

    if any(w in q for w in ["deposit", "escrow", "refund", "ghost"]):
        return (
            "How HireTrust Refundable Deposits Work:\n"
            "1. Candidates pay a small deposit (e.g., Rs 2,000 fresher / Rs 5,000 mid-level) via Razorpay Test Mode.\n"
            "2. Funds stay locked in escrow — companies cannot keep your deposit.\n"
            "3. Automatic 100% refund triggers on rejection, AI-verified withdrawal, job closure/freeze, onboarding, or 7-day employer silence."
        )

    return (
        "Hi! I'm the HireTrust AI Assistant. Try asking:\n"
        "• 'Analyze my resume & tell me what is missing'\n"
        "• 'Show me remote or fresher Python/React jobs'\n"
        "• 'How do Credits & Subscriptions differ?'\n"
        "• 'Check my application & deposit status' or 'Who are my top recommended candidates?'"
    )


def evaluate_withdrawal_proof(proof: str) -> dict:
    txt = (proof or "").strip()
    low = txt.lower()
    if len(txt) < 5 or re.fullmatch(r"([a-z0-9])\1+", low) or low in {"test", "testing", "none", "na", "n/a", "asdf", "asdfg", "qwerty"}:
        return {"valid": False, "confidence": 18, "reason": "Provide a genuine withdrawal reason (e.g. accepted another offer, medical emergency, relocation, or role mismatch)."}
    valid_terms = [
        "offer", "accepted", "joined", "health", "medical", "family", "emergency", "relocat",
        "salary", "location", "personal", "exam", "university", "college", "notice", "schedule",
        "proof", "letter", "reason", "unavailable", "shift",
    ]
    matched = [w for w in valid_terms if w in low]
    if matched:
        return {
            "valid": True,
            "confidence": min(97, 86 + 3 * len(matched)),
            "reason": f"AI Refund Eval verified valid justification ({', '.join(matched[:3])}) — automatic escrow refund approved.",
        }
    words = [w for w in re.findall(r"[a-z]{2,}", low)]
    if len(words) >= 2:
        return {
            "valid": True,
            "confidence": 82,
            "reason": "AI Refund Eval accepted structured candidate withdrawal explanation — automatic escrow refund approved.",
        }
    return {"valid": False, "confidence": 32, "reason": "Explanation too vague for escrow verification. Please write a clear reason (2+ descriptive words)."}


def generate_candidate_resume(name: str, skills: list[str], exp: int = 0, edu: str = "", loc: str = "", target: str = "") -> tuple[str, str]:
    sk_str = ", ".join(skills[:6]) if skills else "Python, SQL, Problem Solving"
    role_lbl = target or (f"{skills[0]} Specialist" if skills else "Software & Analytics Professional")
    edu_lbl = edu or "Graduate Degree"
    summary = (
        f"Results-driven {role_lbl} with {exp}+ years of practical experience across {sk_str}. "
        f"Backed by {edu_lbl} and based in {loc or 'India'}, focused on shipping reliable solutions and measurable outcomes."
    )
    work = (
        f"{role_lbl} · Key Contributions ({max(1, exp)} yrs)\n"
        f"- Delivered production deliverables utilizing {sk_str} with strong code & data quality.\n"
        f"- Collaborated with product, engineering, and operations teams to meet sprint milestones."
    )
    return summary, work


def _pdf_decode_literal(buf: bytes) -> str:
    out = bytearray()
    i = 0
    while i < len(buf):
        b = buf[i]
        if b == 92 and i + 1 < len(buf):  # backslash
            nxt = buf[i + 1]
            if nxt in (110, 114):
                out.append(10)
            elif nxt == 116:
                out.append(9)
            elif nxt in (40, 41, 92):
                out.append(nxt)
            elif 48 <= nxt <= 55:
                oct_m = re.match(rb"^[0-7]{1,3}", buf[i + 1:i + 4])
                if oct_m:
                    out.append(int(oct_m.group(0), 8) & 0xFF)
                    i += len(oct_m.group(0))
            else:
                out.append(nxt)
            i += 2
        else:
            out.append(b)
            i += 1
    try:
        return out.decode("utf-8")
    except UnicodeDecodeError:
        return out.decode("latin-1", errors="ignore")


def extract_resume_text(raw_bytes: bytes, filename: str = "") -> str:
    ext = Path(filename or "").suffix.lower()
    if ext == ".docx":
        try:
            with zipfile.ZipFile(io.BytesIO(raw_bytes)) as zf:
                xml_bytes = zf.read("word/document.xml")
            root = ET.fromstring(xml_bytes)
            paras = []
            for p in root.iter():
                if p.tag.endswith("}p"):
                    runs = [t.text for t in p.iter() if t.tag.endswith("}t") and t.text]
                    if runs:
                        paras.append("".join(runs))
            return "\n".join(paras)
        except Exception:
            pass

    if ext == ".pdf" or raw_bytes.startswith(b"%PDF"):
        chunks: list[bytes] = [raw_bytes]
        for m in re.finditer(rb"stream\r?\n(.*?)\r?\n?endstream", raw_bytes, re.S):
            st = m.group(1)
            for wbits in (15, -15):
                try:
                    chunks.append(zlib.decompress(st, wbits))
                    break
                except Exception:
                    continue
        lines: list[str] = []
        for ch in chunks:
            for block in re.finditer(rb"BT\b(.*?)\bET", ch, re.S):
                btxt = block.group(1)
                for seg in re.split(rb"\r?\n|\b(?:Td|TD|T\*|Tm)\b", btxt):
                    parts: list[str] = []
                    for lit in re.finditer(rb"\(([^()\\]*(?:\\.[^()\\]*)*)\)", seg):
                        s = _pdf_decode_literal(lit.group(1))
                        if s:
                            parts.append(s)
                    if parts:
                        joined = re.sub(r"\s{2,}", " ", "".join(parts)).strip()
                        if joined and joined not in lines:
                            lines.append(joined)
        text = "\n".join(lines).strip()
        if len(text) >= 25:
            return text
        # Fallback: printable ASCII runs from decompressed streams
        raw_text = re.findall(r"[A-Za-z0-9@.,:+/#()\- \n]{5,}", b"\n".join(chunks).decode("latin-1", errors="ignore"))
        return "\n".join(s.strip() for s in raw_text if not s.strip().startswith(("%PDF", "obj", "endobj", "/")))

    # Plain text / RTF fallback
    decoded = ""
    for enc in ("utf-8", "utf-16", "latin-1"):
        try:
            decoded = raw_bytes.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    if ext == ".rtf" or decoded.lstrip().startswith("{\\rtf"):
        decoded = re.sub(r"\\[a-zA-Z]+\-?\d* ?|[{}]", " ", decoded)
    return decoded


KNOWN_SKILLS = [
    "React", "JavaScript", "TypeScript", "HTML", "CSS", "Node.js", "Python", "Django", "Flask", "FastAPI",
    "Java", "Spring Boot", "C++", "C#", "Go", "SQL", "MySQL", "PostgreSQL", "MongoDB", "Redis",
    "Machine Learning", "Deep Learning", "TensorFlow", "PyTorch", "NLP", "Data Analytics", "Data Science",
    "Power BI", "Tableau", "Excel", "Pandas", "NumPy", "AWS", "Azure", "GCP", "Docker", "Kubernetes", "Git",
    "REST APIs", "GraphQL", "Figma", "UI/UX", "Wireframing", "Prototyping", "SEO", "CRM", "Digital Marketing",
    "Financial Modeling", "Accounting", "Audit", "Risk", "Clinical Operations", "Healthcare", "Medical Coding",
]
KNOWN_CITIES = [
    "Hyderabad", "Bengaluru", "Bangalore", "Mumbai", "Pune", "Chennai", "Delhi", "New Delhi",
    "Gurugram", "Gurgaon", "Noida", "Kolkata", "Ahmedabad", "Jaipur", "Kochi", "Remote",
]


def parse_resume_text(text: str, filename: str = "") -> dict:
    clean_lines = [re.sub(r"\s+", " ", ln).strip() for ln in (text or "").splitlines()]
    clean_lines = [ln for ln in clean_lines if ln]
    full = "\n".join(clean_lines)
    low = full.lower()

    # Contact & Links
    linkedin_m = re.search(r"(?:https?://)?(?:www\.)?linkedin\.com/in/[A-Za-z0-9._-]+", full, re.I)
    github_m = re.search(r"(?:https?://)?(?:www\.)?github\.com/[A-Za-z0-9._-]+", full, re.I)

    # Name heuristic: first header line without email/phone/http/"resume"
    name = ""
    for ln in clean_lines[:5]:
        if any(k in ln.lower() for k in ("@", "http", "linkedin", "github", "resume", "curriculum", "cv", "phone", "mobile")):
            continue
        if 2 <= len(ln) <= 50 and re.fullmatch(r"[A-Za-z .'-]+", ln):
            name = ln.title() if ln.isupper() else ln
            break
    if not name and filename:
        stem = re.sub(r"(?i)(resume|cv|_|-|\d)+", " ", Path(filename).stem).strip()
        if 2 <= len(stem) <= 45:
            name = stem.title()

    # Skills extraction
    found_skills: list[str] = []
    for sk in KNOWN_SKILLS:
        pat = r"(?<![A-Za-z0-9])" + re.escape(sk.lower()) + r"(?![A-Za-z0-9])"
        if re.search(pat, low):
            found_skills.append(sk)

    # Split into logical sections
    section_re = re.compile(
        r"^(summary|professional summary|career objective|objective|profile|about me|"
        r"education|academic background|academic details|qualifications|"
        r"skills|technical skills|core competencies|key skills|"
        r"experience|work experience|employment history|professional experience|internships?|"
        r"projects|key projects|academic projects|"
        r"certifications?|certificates|licenses|"
        r"languages)\b[:\- ]*(.*)$",
        re.I,
    )
    sections: dict[str, list[str]] = {}
    cur_sec = "header"
    for ln in clean_lines:
        m = section_re.match(ln)
        if m and len(ln.split()) <= 6:
            key = m.group(1).lower()
            if "summar" in key or "object" in key or "profile" in key or "about" in key:
                cur_sec = "summary"
            elif "educat" in key or "academ" in key or "qualif" in key:
                cur_sec = "edu"
            elif "skill" in key or "competen" in key:
                cur_sec = "skills"
            elif "experien" in key or "employ" in key or "intern" in key:
                cur_sec = "work"
            elif "project" in key:
                cur_sec = "projects"
            elif "cert" in key or "licens" in key:
                cur_sec = "certs"
            elif "lang" in key:
                cur_sec = "langs"
            if m.group(2).strip():
                sections.setdefault(cur_sec, []).append(m.group(2).strip())
            continue
        sections.setdefault(cur_sec, []).append(ln)

    if sections.get("skills"):
        for s_ln in sections["skills"]:
            for part in re.split(r"[,|•·/]", s_ln):
                p = part.strip(" :-•\t")
                if 2 <= len(p) <= 28 and p.lower() not in {x.lower() for x in found_skills} and not re.search(r"\d{4}", p):
                    found_skills.append(p)

    # Education fallback from degree lines if no dedicated Education header
    edu_lines = sections.get("edu", [])
    if not edu_lines:
        deg_re = re.compile(r"\b(B\.?Tech|B\.?E\.?|M\.?Tech|M\.?E\.?|BCA|MCA|MBA|B\.?Sc|M\.?Sc|B\.?Com|Ph\.?D|Bachelor|Master|University|Institute|College|CGPA|GPA)\b", re.I)
        edu_lines = [ln for ln in clean_lines if deg_re.search(ln)][:3]

    # Location
    loc = ""
    for city in KNOWN_CITIES:
        if re.search(rf"\b{re.escape(city)}\b", full, re.I):
            loc = "Bengaluru" if city.lower() == "bangalore" else city
            break

    # Years of experience
    exp = 0
    exp_m = re.search(r"(\d{1,2})\+?\s*(?:years?|yrs?)\s*(?:of\s+)?(?:experience|exp)?", low)
    if exp_m:
        exp = min(40, int(exp_m.group(1)))

    # Languages
    langs_found = [lg for lg in ["English", "Hindi", "Telugu", "Tamil", "Kannada", "Malayalam", "Marathi", "Bengali"] if lg.lower() in low]
    langs = ", ".join(langs_found) if langs_found else ""

    # Headline
    headline = ""
    if found_skills:
        headline = f"{found_skills[0]} & {found_skills[1]} Professional" if len(found_skills) >= 2 else f"{found_skills[0]} Professional"

    summary = "\n".join(sections.get("summary", [])[:4]).strip()
    if not summary and found_skills:
        summary = f"Professional skilled in {', '.join(found_skills[:6])}" + (f" with {exp}+ years of experience." if exp else ".")

    return {
        "name": name,
        "headline": headline,
        "edu": "\n".join(edu_lines[:4]).strip(),
        "skills": found_skills[:14],
        "exp": exp,
        "loc": loc,
        "linkedin": ("https://" + linkedin_m.group(0).lstrip("https://")) if linkedin_m else "",
        "github": ("https://" + github_m.group(0).lstrip("https://")) if github_m else "",
        "certs": ", ".join(sections.get("certs", [])[:3]).strip(),
        "langs": langs or (", ".join(sections.get("langs", [])[:2]).strip()),
        "summary": summary,
        "work": "\n".join(sections.get("work", [])[:8]).strip(),
        "projects": "\n".join(sections.get("projects", [])[:6]).strip(),
    }


def find_user(db: dict, user_id: str | None) -> dict | None:
    if not user_id:
        return None
    return next((u for u in db["users"] if u["id"] == user_id), None)


def public_user(user: dict) -> dict:
    out = {k: v for k, v in user.items() if k != "password"}
    out["credits"] = ensure_credits(user)
    out["planMeta"] = PLAN_META.get(user.get("plan", ""), {})
    return out


def _has_resume_file(rel: str) -> bool:
    rel_clean = str(rel or "").strip()
    if not rel_clean or "/" in rel_clean or "\\" in rel_clean:
        return False
    if (DATA_DIR / "resumes" / rel_clean).is_file():
        return True
    if _cloud_mode():
        if rel_clean in _RESUME_EXISTS_CACHE:
            return _RESUME_EXISTS_CACHE[rel_clean]
        exists = _cloud_get(f"resume:{rel_clean}") is not None
        _RESUME_EXISTS_CACHE[rel_clean] = exists
        return exists
    return False


def _save_resume_bytes(rel_name: str, raw_bytes: bytes) -> None:
    res_dir = DATA_DIR / "resumes"
    res_dir.mkdir(parents=True, exist_ok=True)
    fpath = res_dir / rel_name
    fpath.write_bytes(raw_bytes)
    try:
        os.chmod(fpath, 0o600)
    except OSError:
        pass
    _RESUME_EXISTS_CACHE[rel_name] = True
    if _cloud_mode():
        _cloud_set(f"resume:{rel_name}", base64.b64encode(raw_bytes).decode("ascii"))


def _read_resume_bytes(rel_name: str) -> bytes | None:
    rel_clean = str(rel_name or "").strip()
    if not rel_clean:
        return None
    res_root = (DATA_DIR / "resumes").resolve()
    target = (res_root / rel_clean).resolve()
    if not target.is_relative_to(res_root):
        return None
    if target.is_file():
        return target.read_bytes()
    if _cloud_mode():
        b64 = _cloud_get(f"resume:{rel_clean}")
        if b64:
            raw = base64.b64decode(b64)
            try:
                res_root.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
            except OSError:
                pass
            _RESUME_EXISTS_CACHE[rel_clean] = True
            return raw
    return None


def candidate_resume_payload(user: dict) -> dict:
    base = {k: v for k, v in public_user(user).items() if k != "resumeFile"}
    defaults = {
        "edu": "Not specified",
        "headline": "",
        "resumeTemplate": "modern",
        "sal": 0,
        "avail": "Immediate",
        "notice": 30,
        "summary": "Motivated candidate open to relevant opportunities.",
        "work": "",
        "projects": "",
        "certs": "",
        "langs": "English",
        "linkedin": "",
        "github": "",
        "portfolio": "",
        "resume": "",
    }
    for k, val in defaults.items():
        if not base.get(k):
            base[k] = val
    rel = str(user.get("resumeFile") or "").strip()
    base["hasResumeFile"] = _has_resume_file(rel)
    return base


def app_refunded_amount(app: dict, job_deposit: int) -> int:
    if app.get("refundedAmount") is not None:
        return max(0, int(app["refundedAmount"]))
    if app.get("dep") == "Refunded":
        return max(0, int(job_deposit))
    return 0


def refund_app(db: dict, app: dict, reason: str, amount: int | None = None) -> dict | None:
    if app.get("dep") != "Held":
        return None
    job = next((j for j in db["jobs"] if j["id"] == app["jid"]), None)
    cand = find_user(db, app["cid"])
    co = find_user(db, job["cid"]) if job else None
    max_dep = max(0, int(job.get("deposit", 0))) if job else 0
    refund_amt = max_dep if amount is None else max(0, min(max_dep, int(amount)))
    forfeited_amt = max(0, max_dep - refund_amt)
    app["refundedAmount"] = refund_amt
    app["forfeitedAmount"] = forfeited_amt
    if refund_amt >= max_dep:
        app["dep"] = "Refunded"
    elif refund_amt > 0:
        app["dep"] = "Partial Refund"
    else:
        app["dep"] = "No Refund"
    app["why"] = reason
    if job and refund_amt > 0:
        db["refundedTotal"] = db.get("refundedTotal", 0) + refund_amt
    if cand and job:
        if refund_amt >= max_dep:
            sub = f"Deposit refunded: {money_rs(refund_amt)} for {job['title']}"
            intro = f"Your full deposit of {money_rs(refund_amt)} for {job['title']} has been refunded."
        elif refund_amt > 0:
            sub = f"Partial deposit refunded: {money_rs(refund_amt)} of {money_rs(max_dep)} for {job['title']}"
            intro = (
                f"A partial refund of {money_rs(refund_amt)} (out of {money_rs(max_dep)} deposit, "
                f"{money_rs(forfeited_amt)} retained per company policy) has been processed for {job['title']}."
            )
        else:
            sub = f"Deposit update: {money_rs(0)} refunded for {job['title']}"
            intro = (
                f"The company set your refund to {money_rs(0)} out of your {money_rs(max_dep)} deposit for {job['title']} "
                f"(deposit forfeited under hiring/attendance policy)."
            )
        _, mail_res = send_email_record(
            {
                "to": cand["email"],
                "event": "application_update",
                "candidateName": cand["name"],
                "companyName": co["name"] if co else "HireTrust",
                "jobTitle": job["title"],
                "stage": app["stage"],
                "subject": sub,
                "body": f"Hi {cand['name']},\n\n{intro}\nReason: {reason}\n\nRegards,\nHireTrust Escrow",
            }
        )
        return mail_res
    return None


def check_response_buffers(db: dict) -> bool:
    changed = False
    ts = now_ms()
    for app in db["apps"]:
        if app.get("dep") == "Held" and app.get("stage") not in FINAL_STAGES:
            job = next((j for j in db["jobs"] if j["id"] == app["jid"]), None)
            buf_days = int(job.get("buffer", 7)) if job else 7
            if ts - int(app.get("t", ts)) > buf_days * DAY_MS:
                refund_app(db, app, f"Company exceeded the {buf_days}-day response buffer")
                changed = True
    return changed


def parse_exp_filter(exp_label: str) -> int | None:
    if not exp_label or exp_label == "Experience":
        return None
    if "Fresher" in exp_label:
        return 0
    if "1" in exp_label and "3" in exp_label:
        return 3
    if "3" in exp_label and "5" in exp_label:
        return 5
    if "5+" in exp_label:
        return 10
    m = re.search(r"\d+", exp_label)
    return int(m.group(0)) if m else None


class HireTrustHandler(BaseHTTPRequestHandler):
    server_version = "HireTrustHTTP/2.0"

    def setup(self) -> None:
        super().setup()
        if getattr(self, "connection", None) is not None:
            try:
                self.connection.settimeout(10)
            except OSError:
                pass

    def _client_ip(self) -> str:
        peer = (getattr(self, "client_address", None) or ("127.0.0.1", 0))[0]
        if peer in {"127.0.0.1", "::1"}:
            xff = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
            if xff:
                return xff
        return peer

    def _send_security_headers(self) -> None:
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "strict-origin-when-cross-origin")
        self.send_header("Permissions-Policy", "camera=(), microphone=(), geolocation=()")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self' https://fonts.googleapis.com https://fonts.gstatic.com; "
            "img-src 'self' data: blob:; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; "
            "script-src 'self' 'unsafe-inline'; object-src 'none'; frame-ancestors 'none'; base-uri 'self'",
        )

    def _enforce_rate_limit(self, bucket: str, limit: int, window_sec: int = 60) -> bool:
        ok, rem, retry = check_rate_limit(self._client_ip(), bucket, limit, window_sec)
        self._rl_limit = limit
        self._rl_rem = rem
        if not ok:
            self._send_json(
                HTTPStatus.TOO_MANY_REQUESTS,
                {"error": f"Rate limit exceeded ({limit} requests/{window_sec}s). Retry in {retry}s."},
                {"Retry-After": str(retry)},
            )
            return False
        return True

    def _check_csrf(self) -> bool:
        host_hdr = (self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or "").split(",")[0].strip().lower()
        for hdr in ("Origin", "Referer"):
            val = (self.headers.get(hdr) or "").strip()
            if val:
                netloc = urlparse(val).netloc.lower()
                if netloc and host_hdr and netloc != host_hdr:
                    self._send_json(HTTPStatus.FORBIDDEN, {"error": f"Cross-origin request blocked ({hdr} mismatch)"})
                    return False
        return True

    def _cookie_suffix(self) -> str:
        proto = (self.headers.get("X-Forwarded-Proto") or "").strip().lower()
        sec = "; Secure" if proto == "https" else ""
        return f"Path=/; HttpOnly; SameSite=Lax{sec}"

    def _current_user(self, db: dict) -> dict | None:
        raw_cookie = self.headers.get("Cookie", "")
        if not raw_cookie:
            return None
        cookie = SimpleCookie()
        try:
            cookie.load(raw_cookie)
        except Exception:
            return None
        morsel = cookie.get("ht_sid")
        if not morsel:
            return None
        uid_val = verify_session_token(morsel.value)
        return find_user(db, uid_val)

    def _send_json(self, status: int, data, headers: dict | None = None) -> None:
        raw = json.dumps(data).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.send_header("Cache-Control", "no-store")
        self._send_security_headers()
        if hasattr(self, "_rl_limit"):
            self.send_header("X-RateLimit-Limit", str(self._rl_limit))
            self.send_header("X-RateLimit-Remaining", str(self._rl_rem))
        if headers:
            for k, v in headers.items():
                self.send_header(k, v)
        self.end_headers()
        self.wfile.write(raw)

    def _read_json(self, max_bytes: int = 1_000_000) -> dict | None:
        try:
            length = int(self.headers.get("Content-Length", "0") or 0)
        except ValueError:
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid Content-Length"})
            return None
        if length < 0 or length > max_bytes:
            self._send_json(HTTPStatus.REQUEST_ENTITY_TOO_LARGE, {"error": f"Payload exceeds {max_bytes // 1000} KB limit"})
            return None
        raw = self.rfile.read(length) if length else b""
        try:
            data = json.loads(raw.decode("utf-8") or "{}")
            return data if isinstance(data, dict) else {}
        except (json.JSONDecodeError, UnicodeDecodeError):
            self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid JSON body"})
            return None

    def _serve_static(self, req_path: str) -> None:
        rel = (req_path or "/").lstrip("/") or "index.html"
        parts = Path(rel).parts
        if any(p.startswith(".") or p in {"data", "__pycache__"} for p in parts):
            self.send_error(HTTPStatus.FORBIDDEN, "Access denied")
            return
        allowed_images = {".jpg", ".jpeg", ".png", ".webp"}
        is_allowed = rel == "index.html" or (rel.startswith("images/") and Path(rel).suffix.lower() in allowed_images)
        if not is_allowed:
            self.send_error(HTTPStatus.NOT_FOUND, "Not found")
            return
        target = (BASE_DIR / rel).resolve()
        try:
            target.relative_to(BASE_DIR.resolve())
        except ValueError:
            self.send_error(HTTPStatus.FORBIDDEN, "Access denied")
            return
        if not target.is_file():
            self.send_error(HTTPStatus.NOT_FOUND, "Not found")
            return
        ctype, _ = mimetypes.guess_type(str(target))
        content = target.read_bytes()
        self.send_response(HTTPStatus.OK)
        self.send_header("Content-Type", ctype or "application/octet-stream")
        self.send_header("Content-Length", str(len(content)))
        self._send_security_headers()
        self.end_headers()
        self.wfile.write(content)

    def do_GET(self) -> None:
        if not CONCURRENCY_SEM.acquire(blocking=False):
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "Server busy — try again in a moment"}, {"Retry-After": "2"})
            return
        try:
            self._handle_get()
        finally:
            CONCURRENCY_SEM.release()

    def _handle_get(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        qs = parse_qs(parsed.query)
        if path.startswith("/api/") and not self._enforce_rate_limit("api", 180, 60):
            return

        if path == "/robots.txt":
            proto = "https" if (self.headers.get("X-Forwarded-Proto") or "").strip().lower() == "https" else "http"
            host_hdr = (self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or "127.0.0.1:8000").split(",")[0].strip()
            robots = (
                "User-agent: *\n"
                "Allow: /\n"
                "Disallow: /api/\n"
                "Disallow: /data/\n"
                f"Sitemap: {proto}://{host_hdr}/sitemap.xml\n"
            ).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(robots)))
            self.end_headers()
            self.wfile.write(robots)
            return

        if path == "/sitemap.xml":
            proto = "https" if (self.headers.get("X-Forwarded-Proto") or "").strip().lower() == "https" else "http"
            host_hdr = html.escape((self.headers.get("X-Forwarded-Host") or self.headers.get("Host") or "127.0.0.1:8000").split(",")[0].strip())
            db = load_db()
            urls = [f"{proto}://{host_hdr}/"] + [
                f"{proto}://{host_hdr}/?job={html.escape(j['id'])}"
                for j in db.get("jobs", [])
                if j.get("status") == "Open"
            ]
            xml = (
                '<?xml version="1.0" encoding="UTF-8"?>\n'
                '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
                + "".join(f"  <url><loc>{u}</loc><changefreq>daily</changefreq></url>\n" for u in urls)
                + "</urlset>\n"
            ).encode("utf-8")
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "application/xml; charset=utf-8")
            self.send_header("Content-Length", str(len(xml)))
            self.end_headers()
            self.wfile.write(xml)
            return

        if not path.startswith("/api/"):
            self._serve_static(path)
            return

        db = load_db()
        if check_response_buffers(db):
            save_db(db)
        me = self._current_user(db)

        if path == "/api/candidates":
            if not me or me["role"] not in {"recruiter", "admin"}:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can search candidates"})
                return
            q = (qs.get("q", [""])[0] or "").strip().lower()
            out = []
            for u in db["users"]:
                if u.get("role") != "candidate":
                    continue
                hay = " ".join([
                    str(u.get("name", "")),
                    str(u.get("email", "")),
                    " ".join(u.get("skills", [])),
                    str(u.get("loc", "")),
                    str(u.get("edu", "")),
                    str(u.get("summary", "")),
                    str(u.get("work", "")),
                    str(u.get("projects", "")),
                ]).lower()
                if q and q not in hay:
                    continue
                out.append(candidate_resume_payload(u))
            out.sort(key=lambda u: (PLAN_PRIORITY.get(u.get("plan", ""), 0), float(u.get("exp") or 0)), reverse=True)
            self._send_json(HTTPStatus.OK, out)
            return

        if path == "/api/health":
            base_hp = {"ok": True, "workerPort": int(os.environ.get("PORT", "8000") or 8000)}
            if not me or me["role"] not in {"recruiter", "admin"}:
                self._send_json(HTTPStatus.OK, base_hp)
                return
            cfg = smtp_config()
            self._send_json(
                HTTPStatus.OK,
                {
                    **base_hp,
                    "smtpConfigured": cfg["configured"],
                    "smtpHost": cfg["host"] if cfg["configured"] else "",
                    "smtpPort": cfg["port"],
                    "smtpUser": cfg["user"] if cfg["configured"] else "",
                    "smtpFrom": cfg["from"],
                    "security": {
                        "passwordHashing": "PBKDF2-HMAC-SHA256",
                        "sessionAuth": "HMAC-SHA256",
                        "rateLimiting": True,
                        "csrfProtection": True,
                    },
                    "storage": _cloud_mode() or "local_json",
                },
            )
            return

        if path == "/api/me":
            self._send_json(HTTPStatus.OK, candidate_resume_payload(me) if me and me.get("role") == "candidate" else (public_user(me) if me else None))
            return

        m_cand_res = re.fullmatch(r"/api/candidates/([^/]+)/resume", path)
        if m_cand_res:
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            cid = m_cand_res.group(1)
            if me["role"] == "candidate" and me["id"] != cid:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Candidate resumes are visible to recruiters"})
                return
            cand = find_user(db, cid)
            rel = str((cand or {}).get("resumeFile") or "").strip()
            data = _read_resume_bytes(rel) if (cand and rel) else None
            if not cand or not rel or data is None:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "No uploaded resume file stored yet"})
                return
            safe_name = re.sub(r"[^A-Za-z0-9._-]", "_", Path(cand.get("resume") or rel).name) or "resume.pdf"
            is_pdf = Path(safe_name).suffix.lower() == ".pdf" and data.lstrip().startswith(b"%PDF")
            disp = "inline" if is_pdf else "attachment"
            ctype = "application/pdf" if is_pdf else "application/octet-stream"
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Disposition", f'{disp}; filename="{safe_name}"')
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self._send_security_headers()
            self.end_headers()
            self.wfile.write(data)
            return

        m_cand = re.fullmatch(r"/api/candidates/([^/]+)", path)
        if m_cand:
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            cid = m_cand.group(1)
            if me["role"] == "candidate" and me["id"] != cid:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Candidate resumes are visible to recruiters"})
                return
            cand = find_user(db, cid)
            if not cand or cand.get("role") != "candidate":
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Candidate not found"})
                return
            self._send_json(HTTPStatus.OK, candidate_resume_payload(cand))
            return

        if path == "/api/stats":
            open_jobs = [j for j in db["jobs"] if j["status"] == "Open"]
            companies = [u for u in db["users"] if u["role"] == "recruiter"]
            cands = [u for u in db["users"] if u["role"] == "candidate"]
            self._send_json(
                HTTPStatus.OK,
                {
                    "jobs": len(open_jobs),
                    "companies": len(companies),
                    "candidates": len(cands),
                    "refunded": db.get("refundedTotal", 0),
                },
            )
            return

        m_co = re.fullmatch(r"/api/companies/([^/]+)", path)
        if m_co:
            co = find_user(db, m_co.group(1))
            if not co or co.get("role") != "recruiter":
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Company not found"})
                return
            co_jobs = [
                {
                    **j,
                    "company": co["name"],
                    "photo": job_photo(j, co, idx),
                    "match": match_score(me, j) if me and me["role"] == "candidate" else None,
                }
                for idx, j in enumerate(db["jobs"])
                if j["cid"] == co["id"] and j["status"] == "Open"
            ]
            self._send_json(
                HTTPStatus.OK,
                {
                    "id": co["id"],
                    "name": co["name"],
                    "industry": co.get("industry", "Technology"),
                    "size": co.get("size", "51-200"),
                    "loc": co.get("loc", "India"),
                    "plan": co.get("plan", "Startup Employer"),
                    "photo": co.get("photo", "images/office-interior.jpg"),
                    "about": f"{co['name']} is a verified HireTrust employer in {co.get('industry', 'Technology')} ({co.get('size', '51-200')} employees) committed to transparent hiring timelines and automatic deposit protection.",
                    "open": len(co_jobs),
                    "jobs": co_jobs,
                },
            )
            return

        if path == "/api/companies":
            out = []
            for u in db["users"]:
                if u["role"] == "recruiter":
                    open_cnt = sum(1 for j in db["jobs"] if j["cid"] == u["id"] and j["status"] == "Open")
                    out.append(
                        {
                            "id": u["id"],
                            "name": u["name"],
                            "industry": u.get("industry", ""),
                            "size": u.get("size", ""),
                            "loc": u.get("loc", ""),
                            "plan": u.get("plan", "Startup Employer"),
                            "photo": u.get("photo", "images/office-interior.jpg"),
                            "open": open_cnt,
                        }
                    )
            self._send_json(HTTPStatus.OK, out)
            return

        if path == "/api/jobs":
            kw = (qs.get("kw", [""])[0] or "").strip().lower()
            loc = (qs.get("loc", [""])[0] or "").strip().lower()
            cat = (qs.get("cat", [""])[0] or "").strip().upper()
            mode_f = (qs.get("mode", [""])[0] or "").strip().lower()
            exp_max = parse_exp_filter(qs.get("exp", [""])[0] or "")
            mine = qs.get("mine", ["0"])[0] == "1"

            out = []
            for idx, j in enumerate(db["jobs"]):
                co = find_user(db, j["cid"])
                co_name = co["name"] if co else "Company"
                if mine and me and me["role"] == "recruiter":
                    if j["cid"] != me["id"]:
                        continue
                else:
                    if j["status"] != "Open":
                        continue
                hay = f"{j['title']} {' '.join(j.get('skills', []))} {j.get('dept', '')} {co_name}".lower()
                if kw and kw not in hay:
                    continue
                if loc and loc not in j["loc"].lower():
                    continue
                if cat and not matches_category(j, cat):
                    continue
                if mode_f and mode_f != "all" and j.get("mode", "").lower() != mode_f:
                    continue
                if exp_max is not None and int(j.get("exp", 0)) > exp_max:
                    continue
                item = {
                    **j,
                    "company": co_name,
                    "photo": job_photo(j, co, idx),
                    "match": match_score(me, j) if me and me["role"] == "candidate" else None,
                }
                out.append(item)
            if me and me["role"] == "candidate" and not mine:
                out.sort(key=lambda x: x.get("match") or 0, reverse=True)
            self._send_json(HTTPStatus.OK, out)
            return

        if path == "/api/recommendations":
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            if me["role"] == "recruiter":
                job_id = (qs.get("jobId", [""])[0] or "").strip() or None
                self._send_json(HTTPStatus.OK, recommend_candidates_for_recruiter(db, me["id"], job_id))
                return
            if me["role"] != "candidate":
                self._send_json(HTTPStatus.OK, [])
                return
            open_jobs = []
            for idx, j in enumerate(db["jobs"]):
                if j["status"] != "Open":
                    continue
                co = find_user(db, j["cid"])
                open_jobs.append(
                    {
                        **j,
                        "company": co["name"] if co else "Company",
                        "photo": job_photo(j, co, idx),
                        "match": match_score(me, j),
                    }
                )
            open_jobs.sort(key=lambda x: x["match"], reverse=True)
            self._send_json(HTTPStatus.OK, open_jobs)
            return

        if path == "/api/apps":
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            out = []
            for a in db["apps"]:
                job = next((j for j in db["jobs"] if j["id"] == a["jid"]), None)
                if not job:
                    continue
                cand = find_user(db, a["cid"])
                co = find_user(db, job["cid"])
                if me["role"] == "candidate" and a["cid"] != me["id"]:
                    continue
                if me["role"] == "recruiter" and job["cid"] != me["id"]:
                    continue
                out.append(
                    {
                        **a,
                        "job": job["title"],
                        "deposit": job["deposit"],
                        "company": co["name"] if co else "Company",
                        "cand": cand["name"] if cand else "Candidate",
                        "candEmail": cand["email"] if cand else "",
                        "match": match_score(cand, job) if cand else 0,
                    }
                )
            self._send_json(HTTPStatus.OK, out)
            return

        if path in {"/api/mail", "/api/emails"}:
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            outbox = read_outbox()
            to_filter = (qs.get("to", [""])[0] or "").strip().lower()
            if me["role"] == "recruiter":
                me_em = me["email"].lower()
                me_nm = me["name"].lower()
                outbox = [
                    m for m in outbox
                    if m.get("to", "").lower() == me_em
                    or m.get("companyId") == me["id"]
                    or (
                        not m.get("companyId")
                        and m.get("companyName", "").lower() == me_nm
                        and m.get("event") in {"shortlisted_interview", "interview_scheduled", "offer_letter_received"}
                    )
                ]
            elif me["role"] != "admin":
                outbox = [m for m in outbox if m.get("to", "").lower() == me["email"].lower()]
            if path == "/api/mail":
                self._send_json(HTTPStatus.OK, outbox)
                return
            if to_filter:
                outbox = [m for m in outbox if m.get("to", "").lower() == to_filter]
            self._send_json(HTTPStatus.OK, {"ok": True, "emails": outbox})
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown API endpoint"})

    def do_POST(self) -> None:
        if not CONCURRENCY_SEM.acquire(blocking=False):
            self._send_json(HTTPStatus.SERVICE_UNAVAILABLE, {"error": "Server busy — try again in a moment"}, {"Retry-After": "2"})
            return
        try:
            self._handle_post()
        finally:
            CONCURRENCY_SEM.release()

    def _handle_post(self) -> None:
        parsed = urlparse(self.path)
        path = parsed.path
        if not self._check_csrf():
            return
        if path in {"/api/login", "/api/register", "/api/forgot-password", "/api/reset-password"}:
            if not self._enforce_rate_limit("auth", 15, 60):
                return
        elif path.startswith("/api/ai/") or path in {"/api/resume/parse", "/api/recruiter/send-email", "/api/send-email", "/api/smtp-test"}:
            if not self._enforce_rate_limit("heavy", 25, 60):
                return
        elif not self._enforce_rate_limit("api", 180, 60):
            return

        max_len = 4_000_000 if path in {"/api/profile", "/api/resume/parse"} else 1_000_000
        body = self._read_json(max_len)
        if body is None:
            return

        db = load_db()
        me = self._current_user(db)

        if path == "/api/send-email":
            if not me or me["role"] not in {"recruiter", "admin"}:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Recruiter authentication required to send emails"})
                return
            status, result = send_email_record({**body, "companyId": me["id"], "companyName": me["name"]})
            self._send_json(status, result)
            return

        if path == "/api/ai/chat":
            msg_text = (body.get("message") or "").strip()
            history = body.get("history") or []
            if not msg_text:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Message is required"})
                return
            ctx, prompts = build_ai_context(db, me)
            system_prompt = (
                "You are the HireTrust Assistant inside a job portal with refundable application deposits. "
                "Be concise, factual, and helpful. Never invent fake jobs or candidates. Live platform context:\n" + ctx
            )
            reply, ai_mode = call_external_llm(system_prompt, msg_text, history)
            if not reply:
                reply = local_ai_reply(db, me, msg_text)
                ai_mode = "built-in"
            self._send_json(HTTPStatus.OK, {"ok": True, "reply": reply, "mode": ai_mode, "suggestions": prompts})
            return

        if path == "/api/ai/job-description":
            if not me or me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can generate job descriptions"})
                return
            title = (body.get("title") or "").strip()
            if not title:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Enter a job title first"})
                return
            if not consume_credit(me, db, 1):
                self._send_json(HTTPStatus.PAYMENT_REQUIRED, {"error": "Out of AI credits. Upgrade plan or top up credits to generate more descriptions."})
                return
            dept = (body.get("dept") or "").strip()
            skills = [s.strip() for s in str(body.get("skills") or "").split(",") if s.strip()]
            exp = int(body.get("exp") or 0)
            mode = (body.get("mode") or "Hybrid").strip()
            prompt = f"Write a crisp, structured job description (About, Responsibilities, Required Skills, 2 Screening Questions) for {title}, department {dept}, skills {', '.join(skills)}, {exp}+ yrs exp, {mode} mode."
            jd, ai_mode = call_external_llm("You are an HR copywriter. Output plain text only, no markdown asterisks.", prompt, [])
            if not jd:
                jd = generate_job_description(title, dept, skills, exp, mode)
                ai_mode = "built-in"
            self._send_json(HTTPStatus.OK, {"ok": True, "description": jd, "mode": ai_mode, "credits": ensure_credits(me)})
            return

        if path == "/api/ai/resume":
            if not me or me["role"] != "candidate":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only candidates can generate a resume draft"})
                return
            if not consume_credit(me, db, 1):
                self._send_json(HTTPStatus.PAYMENT_REQUIRED, {"error": "Out of AI credits. Upgrade plan or top up credits to generate your AI resume."})
                return
            skills = [s.strip() for s in str(body.get("skills") or "").split(",") if s.strip()] or me.get("skills", [])
            exp_m = re.search(r"\d+", str(body.get("exp") if body.get("exp") is not None else me.get("exp", 0)))
            exp_v = int(exp_m.group(0)) if exp_m else 0
            edu_v = (body.get("edu") or me.get("edu") or "").strip()
            loc_v = (body.get("loc") or me.get("loc") or "").strip()
            target_v = (body.get("target") or "").strip()
            prompt = f"Write a concise 2-sentence professional resume summary and 2 bullet achievements for {me['name']}, {exp_v} yrs exp, skills {', '.join(skills)}, education {edu_v}. Return Summary: ... then Work: ..."
            llm_txt, ai_mode = call_external_llm("You are a career resume writer. Output plain text only.", prompt, [])
            summary, work = generate_candidate_resume(me["name"], skills, exp_v, edu_v, loc_v, target_v)
            if llm_txt and "Summary:" in llm_txt and "Work:" in llm_txt:
                s_part, w_part = llm_txt.split("Work:", 1)
                summary = s_part.replace("Summary:", "").strip() or summary
                work = w_part.strip() or work
            self._send_json(HTTPStatus.OK, {"ok": True, "summary": summary, "work": work, "mode": ai_mode, "credits": ensure_credits(me)})
            return

        if path == "/api/ai/evaluate-refund":
            if not me:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Log in required"})
                return
            proof = (body.get("proof") or "").strip()
            ev = evaluate_withdrawal_proof(proof)
            self._send_json(HTTPStatus.OK, {"ok": True, **ev})
            return

        if path == "/api/resume/parse":
            if not me or me["role"] != "candidate":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only candidates can parse resumes"})
                return
            filename = (body.get("filename") or "resume.txt").strip()
            resume_data = str(body.get("resumeData") or "").strip()
            if not resume_data:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Resume file content is required"})
                return
            b64_part = resume_data.split(",", 1)[1] if "," in resume_data else resume_data
            try:
                raw_bytes = base64.b64decode(b64_part, validate=True)
            except Exception:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid resume file encoding"})
                return
            val_err = _validate_resume_upload(filename, raw_bytes)
            if val_err:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": val_err})
                return
            extracted = extract_resume_text(raw_bytes, filename)
            parsed = parse_resume_text(extracted, filename)
            self._send_json(HTTPStatus.OK, {"ok": True, "parsed": parsed, "extractedChars": len(extracted)})
            return

        if path == "/api/login":
            email = (body.get("email") or "").strip().lower()
            pw = (body.get("password") or "").strip()
            now_s = int(time.time())
            with RATE_LOCK:
                fails, lock_until = LOGIN_FAILS.get(email, (0, 0))
            if lock_until > now_s:
                wait_s = lock_until - now_s
                self._send_json(
                    HTTPStatus.TOO_MANY_REQUESTS,
                    {"error": f"Too many failed login attempts. Account locked for {wait_s}s."},
                    {"Retry-After": str(wait_s)},
                )
                return
            user = next((u for u in db["users"] if u["email"].lower() == email), None)
            if not user:
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "No account found for this email on this server. Click 'Sign up' above (or demo: cand@demo.com / demo1234)."})
                return
            valid_pw = verify_password(pw, user.get("password", ""))
            if not valid_pw:
                with RATE_LOCK:
                    fails, lock_until = LOGIN_FAILS.get(email, (0, 0))
                    if lock_until and lock_until <= now_s:
                        fails = 0
                    fails += 1
                    new_lock = now_s + LOCKOUT_SEC if fails >= MAX_LOGIN_FAILS else 0
                    LOGIN_FAILS[email] = (fails, new_lock)
                if fails >= MAX_LOGIN_FAILS:
                    self._send_json(
                        HTTPStatus.TOO_MANY_REQUESTS,
                        {"error": f"Too many failed login attempts. Account temporarily locked for {LOCKOUT_SEC}s."},
                        {"Retry-After": str(LOCKOUT_SEC)},
                    )
                else:
                    rem_tries = MAX_LOGIN_FAILS - fails
                    self._send_json(HTTPStatus.UNAUTHORIZED, {"error": f"Incorrect password ({rem_tries} attempt(s) left before lockout). Click 'Show' or 'Forgot password?'."})
                return
            with RATE_LOCK:
                LOGIN_FAILS.pop(email, None)
            tok = create_session_token(user["id"])
            self._send_json(HTTPStatus.OK, candidate_resume_payload(user) if user.get("role") == "candidate" else public_user(user), {"Set-Cookie": f"ht_sid={tok}; {self._cookie_suffix()}"})
            return

        if path == "/api/forgot-password":
            email = (body.get("email") or "").strip().lower()
            user = next((u for u in db["users"] if u["email"].lower() == email), None)
            if not user:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "No account found with that email on this server. Use 'Sign up' to create it."})
                return
            if not smtp_config().get("configured"):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Email OTP reset requires live SMTP configured on the server. Log in as company to configure SMTP or Sign up a new account."})
                return
            code = f"{100000 + secrets.randbelow(900000)}"
            RESET_CODES[email] = (code, now_ms() + 15 * 60 * 1000)
            _, email_res = send_email_record(
                {
                    "to": user["email"],
                    "event": "application_update",
                    "candidateName": user["name"],
                    "companyName": "HireTrust Security",
                    "jobTitle": "Password Reset",
                    "stage": "OTP Verification",
                    "subject": "HireTrust Password Reset Code",
                    "body": f"Hi {user['name']},\n\nYour HireTrust password reset code is: {code}\n\nThis code expires in 15 minutes.\n\nRegards,\nHireTrust",
                }
            )
            if email_res.get("status") != "sent_smtp":
                self._send_json(HTTPStatus.BAD_GATEWAY, {"error": email_res.get("error") or "Could not send reset code email via SMTP"})
                return
            self._send_json(HTTPStatus.OK, {"ok": True, "message": f"6-digit reset code sent to {user['email']}"})
            return

        if path == "/api/reset-password":
            email = (body.get("email") or "").strip().lower()
            code = (body.get("code") or "").strip()
            new_pw = (body.get("newPassword") or "").strip()
            if len(new_pw) < 6 or not code:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "6-digit code and new password (6+ chars) are required"})
                return
            entry = RESET_CODES.get(email)
            if not entry or now_ms() > entry[1] or not secrets.compare_digest(entry[0], code):
                self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Invalid or expired verification code"})
                return
            user = next((u for u in db["users"] if u["email"].lower() == email), None)
            if not user:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Account not found"})
                return
            user["password"] = hash_password(new_pw)
            RESET_CODES.pop(email, None)
            with RATE_LOCK:
                LOGIN_FAILS.pop(email, None)
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "message": "Password updated securely. You can log in now."})
            return

        if path == "/api/logout":
            raw_cookie = self.headers.get("Cookie", "")
            if raw_cookie:
                cookie = SimpleCookie()
                try:
                    cookie.load(raw_cookie)
                except Exception:
                    cookie = None
                if cookie and "ht_sid" in cookie:
                    revoke_session_token(cookie["ht_sid"].value)
            self._send_json(HTTPStatus.OK, {"ok": True}, {"Set-Cookie": f"ht_sid=; Max-Age=0; {self._cookie_suffix()}"})
            return

        if path == "/api/register":
            role = (body.get("role") or "candidate").strip()
            if role not in {"candidate", "recruiter"}:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Role must be candidate or recruiter"})
                return
            name = (body.get("name") or "").strip()
            email = (body.get("email") or "").strip().lower()
            pw = (body.get("password") or "").strip()
            if not name or "@" not in email or len(pw) < 6:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Name, valid email, and password (6+ chars) are required"})
                return
            if any(u["email"].lower() == email for u in db["users"]):
                self._send_json(HTTPStatus.CONFLICT, {"error": "Email is already registered"})
                return

            pw_hash = hash_password(pw)
            if role == "recruiter":
                ind = (body.get("industry") or "").strip()
                size = (body.get("size") or "").strip()
                loc = (body.get("loc") or "").strip()
                if not ind or not size or not loc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Industry, company size, and location are required"})
                    return
                new_user = {
                    "id": "r_" + uid(),
                    "role": "recruiter",
                    "name": name,
                    "email": email,
                    "password": pw_hash,
                    "plan": "Startup Employer",
                    "credits": PLAN_META["Startup Employer"]["credits"],
                    "industry": ind,
                    "size": size,
                    "loc": loc,
                    "photo": "images/corporate-tower.jpg",
                }
            else:
                skills = [s.strip() for s in (body.get("skills") or "").split(",") if s.strip()]
                loc = (body.get("loc") or "").strip()
                m_exp = re.search(r"\d+", str(body.get("exp") or "").strip())
                exp = int(m_exp.group(0)) if m_exp else 0
                if not skills or not loc:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Skills and location are required"})
                    return
                new_user = {
                    "id": "c_" + uid(),
                    "role": "candidate",
                    "name": name,
                    "email": email,
                    "password": pw_hash,
                    "plan": "Free Candidate",
                    "credits": PLAN_META["Free Candidate"]["credits"],
                    "skills": skills,
                    "exp": exp,
                    "loc": loc,
                }

            db["users"].append(new_user)
            save_db(db)
            tok = create_session_token(new_user["id"])
            send_email_record(
                {
                    "to": email,
                    "event": "application_update",
                    "candidateName": name,
                    "companyName": "HireTrust",
                    "jobTitle": "Account Registration",
                    "stage": "Welcome",
                    "subject": "Welcome to HireTrust",
                    "body": f"Hi {name},\n\nYour {role} account is ready on HireTrust.\n\nRegards,\nHireTrust",
                }
            )
            payload_user = candidate_resume_payload(new_user) if role == "candidate" else public_user(new_user)
            self._send_json(HTTPStatus.OK, payload_user, {"Set-Cookie": f"ht_sid={tok}; {self._cookie_suffix()}"})
            return

        if not me:
            self._send_json(HTTPStatus.UNAUTHORIZED, {"error": "Please log in first"})
            return

        if path == "/api/profile":
            if me["role"] != "candidate":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only candidates can update a resume profile"})
                return
            if "name" in body and str(body["name"]).strip():
                me["name"] = str(body["name"]).strip()
            if "skills" in body:
                me["skills"] = [s.strip() for s in str(body["skills"]).split(",") if s.strip()]
            for num_field in ["exp", "sal", "notice"]:
                if num_field in body:
                    raw_num = str(body.get(num_field) or "").strip()
                    m = re.search(r"\d+", raw_num.replace(",", ""))
                    me[num_field] = int(m.group(0)) if m else 0
            for field in ["loc", "edu", "headline", "resumeTemplate", "avail", "summary", "work", "projects", "certs", "langs", "linkedin", "github", "portfolio", "resume"]:
                if field in body:
                    me[field] = str(body.get(field) or "").strip()
            resume_data = str(body.get("resumeData") or "").strip()
            if resume_data:
                b64_part = resume_data.split(",", 1)[1] if "," in resume_data else resume_data
                try:
                    raw_bytes = base64.b64decode(b64_part, validate=True)
                except Exception:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid resume file encoding"})
                    return
                safe_base = re.sub(r"[^A-Za-z0-9._-]", "_", Path(me.get("resume") or "resume.pdf").name) or "resume.pdf"
                val_err = _validate_resume_upload(safe_base, raw_bytes)
                if val_err:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": val_err})
                    return
                rel_name = f"{me['id']}_{safe_base}"
                _save_resume_bytes(rel_name, raw_bytes)
                me["resumeFile"] = rel_name
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "user": candidate_resume_payload(me)})
            return

        if path == "/api/apply":
            if me["role"] != "candidate":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only candidates can apply"})
                return
            job_id = body.get("jobId")
            job = next((j for j in db["jobs"] if j["id"] == job_id and j["status"] == "Open"), None)
            if not job:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Open job not found"})
                return
            existing = next((a for a in db["apps"] if a["jid"] == job_id and a["cid"] == me["id"]), None)
            if existing and existing.get("dep") != "Waived":
                self._send_json(HTTPStatus.CONFLICT, {"error": "You have already applied to this role"})
                return
            max_apps = int(PLAN_META.get(me.get("plan", "Free Candidate"), {}).get("maxApps", 5))
            active_cnt = sum(1 for a in db["apps"] if a["cid"] == me["id"] and a.get("stage") not in FINAL_STAGES)
            if not existing and active_cnt >= max_apps:
                self._send_json(HTTPStatus.PAYMENT_REQUIRED, {"error": f"{me['plan']} allows up to {max_apps} active applications. Upgrade your plan for more."})
                return
            pay_id = (body.get("paymentId") or ("pay_rzp_" + uid())).strip()
            pay_method = (body.get("paymentMethod") or "Card").strip()
            card_last4 = (body.get("cardLast4") or "").strip()
            if existing and existing.get("dep") == "Waived":
                existing["dep"] = "Held"
                existing["paymentId"] = pay_id
                existing["paymentMethod"] = pay_method
                existing["cardLast4"] = card_last4
                existing["why"] = "Deposit paid via Razorpay"
                existing["t"] = now_ms()
                app = existing
            else:
                app = {
                    "id": "ap_" + uid(),
                    "jid": job_id,
                    "cid": me["id"],
                    "stage": "Applied",
                    "dep": "Held",
                    "paymentId": pay_id,
                    "paymentMethod": pay_method,
                    "cardLast4": card_last4,
                    "why": "",
                    "proof": "",
                    "iv": "",
                    "offer": "",
                    "t": now_ms(),
                }
                db["apps"].insert(0, app)
            save_db(db)
            co = find_user(db, job["cid"])
            _, cand_mail = send_email_record(
                {
                    "to": me["email"],
                    "event": "application_update",
                    "candidateName": me["name"],
                    "companyName": co["name"] if co else "Company",
                    "jobTitle": job["title"],
                    "stage": "Applied",
                    "subject": f"Application submitted: {job['title']}",
                    "body": f"Hi {me['name']},\n\nYour application for {job['title']} at {co['name'] if co else 'the company'} has been received.\nPayment Ref: {pay_id} ({pay_method}{(' ****' + card_last4) if card_last4 else ''})\nRefundable Deposit Held: {money_rs(job['deposit'])}\n\nRegards,\nHireTrust",
                }
            )
            if co:
                send_email_record(
                    {
                        "to": co["email"],
                        "event": "application_update",
                        "candidateName": me["name"],
                        "companyName": co["name"],
                        "jobTitle": job["title"],
                        "stage": "New Applicant",
                        "subject": f"New applicant for {job['title']}: {me['name']} ({match_score(me, job)}% match)",
                        "body": f"Hi {co['name']},\n\n{me['name']} applied for {job['title']} with a {match_score(me, job)}% skill match and {money_rs(job['deposit'])} deposit held.\n\nRegards,\nHireTrust",
                    }
                )
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "app": app,
                    "emailStatus": (cand_mail or {}).get("status", ""),
                    "emailError": (cand_mail or {}).get("error", ""),
                },
            )
            return

        if path == "/api/jobs":
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can post jobs"})
                return
            max_jobs = int(PLAN_META.get(me.get("plan", "Startup Employer"), {}).get("maxJobs", 5))
            open_cnt = sum(1 for j in db["jobs"] if j["cid"] == me["id"] and j.get("status") == "Open")
            if open_cnt >= max_jobs:
                self._send_json(HTTPStatus.PAYMENT_REQUIRED, {"error": f"{me['plan']} allows up to {max_jobs} open jobs. Upgrade your company plan for more."})
                return
            required = ["title", "dept", "skills", "min", "max", "loc", "exp", "deposit", "buffer", "type", "mode", "descr"]
            if any(not str(body.get(k, "")).strip() for k in required):
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Every job field is required"})
                return
            job = {
                "id": "j_" + uid(),
                "cid": me["id"],
                "title": body["title"].strip(),
                "dept": body["dept"].strip(),
                "skills": [s.strip() for s in str(body["skills"]).split(",") if s.strip()],
                "min": int(body["min"]),
                "max": int(body["max"]),
                "loc": body["loc"].strip(),
                "type": body["type"].strip(),
                "mode": body["mode"].strip(),
                "exp": int(body["exp"]),
                "deposit": int(body["deposit"]),
                "buffer": int(body["buffer"]),
                "descr": body["descr"].strip(),
                "photo": (body.get("photo") or "").strip(),
                "status": "Open",
                "created": now_ms(),
            }
            job["photo"] = job_photo(job, me, len(db["jobs"]))
            db["jobs"].insert(0, job)
            save_db(db)
            self._send_json(HTTPStatus.OK, job)
            return

        m_stage = re.fullmatch(r"/api/apps/([^/]+)/stage", path)
        if m_stage:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can update stages"})
                return
            app_id = m_stage.group(1)
            app = next((a for a in db["apps"] if a["id"] == app_id), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            job = next((j for j in db["jobs"] if j["id"] == app["jid"] and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Not your job application"})
                return

            new_stage = (body.get("stage") or "").strip()
            offer_details = (body.get("offerDetails") or "").strip()
            interview_at = (body.get("interviewAt") or "").strip()
            if not new_stage:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Stage is required"})
                return

            app["stage"] = new_stage
            app["t"] = now_ms()
            if offer_details:
                app["offer"] = offer_details
            if interview_at:
                app["iv"] = interview_at

            cand = find_user(db, app["cid"])
            email_result = None
            if cand:
                stage_events = {
                    "Shortlisted": "shortlisted_interview",
                    "Assessment": "assessment_invited",
                    "Technical Interview": "technical_interview",
                    "HR Interview": "hr_interview",
                    "Selected": "candidate_selected",
                    "Offer Letter Received": "offer_letter_received",
                }
                ev_name = stage_events.get(new_stage, "application_update")
                _, email_result = send_email_record(
                    {
                        "to": cand["email"],
                        "event": ev_name,
                        "candidateName": cand["name"],
                        "companyId": me["id"],
                        "companyName": me["name"],
                        "jobTitle": job["title"],
                        "stage": new_stage,
                        "interviewAt": app.get("iv", ""),
                        "offerDetails": app.get("offer", ""),
                    }
                )

            if new_stage == "Rejected":
                refund_app(db, app, "Candidate was rejected")
            elif new_stage == "Joined":
                refund_app(db, app, "Candidate completed onboarding")

            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "app": app, "emailStatus": (email_result or {}).get("status", ""), "emailError": (email_result or {}).get("error", "")})
            return

        m_sched = re.fullmatch(r"/api/apps/([^/]+)/schedule", path)
        if m_sched:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can schedule interviews"})
                return
            app = next((a for a in db["apps"] if a["id"] == m_sched.group(1)), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            job = next((j for j in db["jobs"] if j["id"] == app["jid"] and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Not your job application"})
                return
            dt_val = (body.get("interviewAt") or "").strip()
            if not dt_val:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Pick a date and time"})
                return
            app["iv"] = dt_val
            app["stage"] = "Technical Interview"
            app["t"] = now_ms()
            cand = find_user(db, app["cid"])
            email_result = None
            if cand:
                _, email_result = send_email_record(
                    {
                        "to": cand["email"],
                        "event": "interview_scheduled",
                        "candidateName": cand["name"],
                        "companyId": me["id"],
                        "companyName": me["name"],
                        "jobTitle": job["title"],
                        "stage": app["stage"],
                        "interviewAt": dt_val,
                    }
                )
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "app": app, "emailStatus": (email_result or {}).get("status", ""), "emailError": (email_result or {}).get("error", "")})
            return

        m_del = re.fullmatch(r"/api/apps/([^/]+)/delete", path)
        if m_del:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can remove candidate applications"})
                return
            app_id = m_del.group(1)
            app = next((a for a in db["apps"] if a["id"] == app_id), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            job = next((j for j in db["jobs"] if j["id"] == app["jid"] and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Not your job application"})
                return
            if app.get("dep") == "Held":
                refund_app(db, app, "Application removed by recruiter")
            db["apps"] = [a for a in db["apps"] if a["id"] != app_id]
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "removedId": app_id})
            return

        m_wd = re.fullmatch(r"/api/apps/([^/]+)/withdraw", path)
        if m_wd:
            app = next((a for a in db["apps"] if a["id"] == m_wd.group(1) and a["cid"] == me["id"]), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            proof = (body.get("proof") or "").strip()
            ev = evaluate_withdrawal_proof(proof)
            if not ev["valid"]:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": ev["reason"], "evaluation": ev})
                return
            app["proof"] = proof
            app["refundEval"] = ev
            app["stage"] = "Withdrawn"
            app["t"] = now_ms()
            if app.get("dep") == "Held":
                refund_app(db, app, f"AI Refund Eval ({ev['confidence']}% valid): {proof}")
            elif app.get("dep") == "Waived":
                app["why"] = f"AI Refund Eval ({ev['confidence']}% valid): Withdrew (deposit was waived)"
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "app": app, "evaluation": ev})
            return

        m_prob = re.fullmatch(r"/api/apps/([^/]+)/problem", path)
        if m_prob:
            if me["role"] != "candidate":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only candidates can share an application issue"})
                return
            app = next((a for a in db["apps"] if a["id"] == m_prob.group(1) and a["cid"] == me["id"]), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            problem = (body.get("problem") or "").strip()
            if len(problem) < 4:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Please describe the problem in at least 4 characters"})
                return
            if len(problem) > 800:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Problem description must be 800 characters or fewer"})
                return
            app["problem"] = problem
            app["problemAt"] = utcnow_iso()
            app["t"] = now_ms()
            job = next((j for j in db["jobs"] if j["id"] == app["jid"]), None)
            co = find_user(db, job["cid"]) if job else None
            email_res = None
            if co and job:
                _, email_res = send_email_record(
                    {
                        "to": co["email"],
                        "event": "candidate_problem_shared",
                        "candidateName": me["name"],
                        "companyName": co["name"],
                        "jobTitle": job["title"],
                        "stage": app["stage"],
                        "subject": f"Candidate problem & refund request: {me['name']} ({job['title']})",
                        "body": (
                            f"Hi {co['name']},\n\n"
                            f"{me['name']} ({me['email']}) shared a problem for {job['title']}:\n"
                            f"\"{problem}\"\n\n"
                            f"Open your Company Dashboard to review the problem and initiate a one-click refund if needed.\n\n"
                            f"Regards,\nHireTrust Escrow"
                        ),
                    }
                )
            save_db(db)
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "app": app,
                    "emailStatus": (email_res or {}).get("status", ""),
                    "emailError": (email_res or {}).get("error", ""),
                },
            )
            return

        m_ref = re.fullmatch(r"/api/apps/([^/]+)/refund", path)
        if m_ref:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only companies can initiate deposit refunds"})
                return
            app = next((a for a in db["apps"] if a["id"] == m_ref.group(1)), None)
            if not app:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Application not found"})
                return
            job = next((j for j in db["jobs"] if j["id"] == app["jid"] and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Not your job application"})
                return
            if app.get("dep") != "Held":
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"error": f"Only held deposits can be refunded (current status: {app.get('dep')})"},
                )
                return
            max_dep = max(0, int(job.get("deposit", 0)))
            raw_amt = body.get("amount")
            if raw_amt is None or str(raw_amt).strip() == "":
                req_amt = max_dep
            else:
                try:
                    req_amt = int(float(str(raw_amt).replace(",", "").strip()))
                except (TypeError, ValueError):
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": f"Refund amount must be between Rs 0 and {money_rs(max_dep)}"})
                    return
                if req_amt < 0 or req_amt > max_dep:
                    self._send_json(HTTPStatus.BAD_REQUEST, {"error": f"Refund limit exceeded: choose between Rs 0 and {money_rs(max_dep)}"})
                    return
            reason = (body.get("reason") or "").strip()
            if not reason:
                if req_amt >= max_dep and app.get("problem"):
                    reason = f"Full refund ({money_rs(req_amt)}) approved by {me['name']} for genuine issue: {app['problem']}"
                elif req_amt >= max_dep:
                    reason = f"Full refund ({money_rs(req_amt)}) initiated by {me['name']}"
                elif req_amt > 0:
                    extra = f" — issue: {app['problem']}" if app.get("problem") else " (partial deduction applied)"
                    reason = f"Partial refund ({money_rs(req_amt)} of {money_rs(max_dep)}) initiated by {me['name']}{extra}"
                else:
                    reason = f"No refund (Rs 0 of {money_rs(max_dep)}) — forfeited by {me['name']} (did not attend / policy)"
            email_res = refund_app(db, app, reason, amount=req_amt)
            app["t"] = now_ms()
            save_db(db)
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "app": app,
                    "refundedAmount": req_amt,
                    "maxRefund": max_dep,
                    "emailStatus": (email_res or {}).get("status", ""),
                    "emailError": (email_res or {}).get("error", ""),
                },
            )
            return

        m_jdep = re.fullmatch(r"/api/jobs/([^/]+)/deposit", path)
        if m_jdep:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can update job deposits"})
                return
            job = next((j for j in db["jobs"] if j["id"] == m_jdep.group(1) and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Job not found"})
                return
            try:
                dep = max(0, int(str(body.get("deposit") or "0").replace(",", "").strip()))
            except ValueError:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Enter a valid deposit amount"})
                return
            job["deposit"] = dep
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "job": job})
            return

        m_jstatus = re.fullmatch(r"/api/jobs/([^/]+)/status", path)
        if m_jstatus:
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can update job status"})
                return
            job = next((j for j in db["jobs"] if j["id"] == m_jstatus.group(1) and j["cid"] == me["id"]), None)
            if not job:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Job not found"})
                return
            st = (body.get("status") or "").strip()
            if st not in {"Open", "Frozen", "Closed"}:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid status"})
                return
            job["status"] = st
            if st in {"Frozen", "Closed"}:
                reason = "Company froze hiring" if st == "Frozen" else "Company permanently closed the position"
                for app in db["apps"]:
                    if app["jid"] == job["id"]:
                        refund_app(db, app, reason)
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True, "job": job})
            return

        if path == "/api/candidates/shortlist":
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can shortlist candidates"})
                return
            cand_id = (body.get("candidateId") or "").strip()
            job_id = (body.get("jobId") or "").strip()
            cand = find_user(db, cand_id)
            job = next((j for j in db["jobs"] if j["id"] == job_id and j["cid"] == me["id"]), None)
            if not cand or cand.get("role") != "candidate" or not job:
                self._send_json(HTTPStatus.NOT_FOUND, {"error": "Candidate or job not found"})
                return

            app = next((a for a in db["apps"] if a["cid"] == cand_id and a["jid"] == job_id), None)
            if app:
                app["stage"] = "Shortlisted"
                app["t"] = now_ms()
            else:
                app = {
                    "id": "ap_" + uid(),
                    "jid": job_id,
                    "cid": cand_id,
                    "stage": "Shortlisted",
                    "dep": "Waived",
                    "why": "Shortlisted directly by recruiter",
                    "proof": "",
                    "iv": "",
                    "offer": "",
                    "t": now_ms(),
                }
                db["apps"].insert(0, app)

            _, email_result = send_email_record(
                {
                    "to": cand["email"],
                    "event": "shortlisted_interview",
                    "candidateName": cand["name"],
                    "companyId": me["id"],
                    "companyName": me["name"],
                    "jobTitle": job["title"],
                    "stage": "Shortlisted",
                    "interviewAt": app.get("iv", ""),
                }
            )
            save_db(db)
            self._send_json(
                HTTPStatus.OK,
                {"ok": True, "app": app, "emailStatus": (email_result or {}).get("status", ""), "emailError": (email_result or {}).get("error", "")},
            )
            return

        if path == "/api/recruiter/send-email":
            if me["role"] != "recruiter":
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only recruiters can email candidates"})
                return
            cand_id = (body.get("candidateId") or "").strip()
            job_id = (body.get("jobId") or "").strip()
            to_addr = (body.get("to") or "").strip()
            subject = (body.get("subject") or "").strip()
            text_body = (body.get("body") or "").strip()
            stage_val = (body.get("stage") or "").strip()
            update_stage = bool(body.get("updateStage"))

            cand = find_user(db, cand_id) if cand_id else None
            if not cand and to_addr:
                cand = next((u for u in db["users"] if u.get("role") == "candidate" and u["email"].lower() == to_addr.lower()), None)
            if cand and not to_addr:
                to_addr = cand["email"]
            if not to_addr or "@" not in to_addr:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Select a candidate or enter a valid recipient email"})
                return
            if not subject or not text_body:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Email subject and message body are required"})
                return

            job = next((j for j in db["jobs"] if j["id"] == job_id and j["cid"] == me["id"]), None) if job_id else None
            job_title = job["title"] if job else (body.get("jobTitle") or "Hiring Opportunity").strip()
            app_record = None
            if update_stage and stage_val and cand and job:
                app_record = next((a for a in db["apps"] if a["cid"] == cand["id"] and a["jid"] == job["id"]), None)
                if app_record:
                    app_record["stage"] = stage_val
                    app_record["t"] = now_ms()
                else:
                    app_record = {
                        "id": "ap_" + uid(),
                        "jid": job["id"],
                        "cid": cand["id"],
                        "stage": stage_val,
                        "dep": "Waived",
                        "why": "Emailed directly by recruiter",
                        "proof": "",
                        "iv": "",
                        "offer": "",
                        "t": now_ms(),
                    }
                    db["apps"].insert(0, app_record)
                if stage_val == "Rejected":
                    refund_app(db, app_record, "Candidate was rejected")
                elif stage_val == "Joined":
                    refund_app(db, app_record, "Candidate completed onboarding")
                save_db(db)

            event_name = {
                "Shortlisted": "shortlisted_interview",
                "Assessment": "assessment_invited",
                "Technical Interview": "technical_interview",
                "HR Interview": "hr_interview",
                "Selected": "candidate_selected",
                "Offer Letter Received": "offer_letter_received",
            }.get(stage_val, "application_update")
            status_code, email_result = send_email_record(
                {
                    "to": to_addr,
                    "event": event_name,
                    "candidateName": cand["name"] if cand else (body.get("candidateName") or to_addr.split("@")[0]),
                    "companyId": me["id"],
                    "companyName": me["name"],
                    "jobTitle": job_title,
                    "stage": stage_val or "Direct Message",
                    "subject": subject,
                    "body": text_body,
                }
            )
            self._send_json(
                status_code,
                {
                    "ok": bool(email_result.get("ok")),
                    "app": app_record,
                    "emailStatus": email_result.get("status", ""),
                    "emailError": email_result.get("error", ""),
                    "email": email_result.get("email"),
                },
            )
            return

        if path == "/api/subscribe":
            plan = (body.get("plan") or "").strip()
            plans = CANDIDATE_PLANS if me["role"] == "candidate" else COMPANY_PLANS if me["role"] == "recruiter" else {}
            if plan not in plans:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": f"Invalid plan for {me['role']}"})
                return
            amount = plans[plan]
            pay_id = (body.get("paymentId") or ("sub_rzp_" + uid())).strip() if amount > 0 else ""
            pay_method = (body.get("paymentMethod") or "Card").strip() if amount > 0 else "Free"
            card_last4 = (body.get("cardLast4") or "").strip()
            me["plan"] = plan
            plan_credits = int(PLAN_META.get(plan, {}).get("credits", 10))
            me["credits"] = max(ensure_credits(me), plan_credits)
            me["subscription"] = {
                "plan": plan,
                "amount": amount,
                "status": "active",
                "paymentId": pay_id,
                "paymentMethod": pay_method,
                "cardLast4": card_last4,
                "activatedAt": utcnow_iso(),
            }
            save_db(db)
            email_result = None
            if amount > 0:
                _, email_result = send_email_record(
                    {
                        "to": me["email"],
                        "event": "application_update",
                        "candidateName": me["name"],
                        "companyName": "HireTrust Billing",
                        "jobTitle": plan,
                        "stage": "Active Subscription",
                        "subject": f"Subscription Activated: {plan}",
                        "body": (
                            f"Hi {me['name']},\n\n"
                            f"Your {plan} subscription ({money_rs(amount)}/mo) is now active with {me['credits']} AI & Priority Credits.\n"
                            f"Razorpay Subscription Ref: {pay_id} ({pay_method}{(' ****' + card_last4) if card_last4 else ''})\n\n"
                            f"Regards,\nHireTrust"
                        ),
                    }
                )
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "user": candidate_resume_payload(me) if me.get("role") == "candidate" else public_user(me),
                    "emailStatus": (email_result or {}).get("status", ""),
                    "emailError": (email_result or {}).get("error", ""),
                },
            )
            return

        if path == "/api/credits/topup":
            pack_id = (body.get("packId") or "pack_25").strip()
            pack = CREDIT_PACKS.get(pack_id)
            if not pack:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "Invalid credit pack"})
                return
            pay_id = (body.get("paymentId") or ("crd_rzp_" + uid())).strip()
            me["credits"] = ensure_credits(me) + int(pack["credits"])
            save_db(db)
            send_email_record(
                {
                    "to": me["email"],
                    "event": "application_update",
                    "candidateName": me["name"],
                    "companyName": "HireTrust Billing",
                    "jobTitle": pack["label"],
                    "stage": "Credits Added",
                    "subject": f"Credits Added: {pack['label']}",
                    "body": f"Hi {me['name']},\n\n{pack['credits']} AI & Priority Credits have been added to your account (Payment Ref: {pay_id}). New balance: {me['credits']} credits.\n\nRegards,\nHireTrust",
                }
            )
            self._send_json(
                HTTPStatus.OK,
                {
                    "ok": True,
                    "user": candidate_resume_payload(me) if me.get("role") == "candidate" else public_user(me),
                },
            )
            return

        if path == "/api/smtp-config":
            if me["role"] not in {"recruiter", "admin"}:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only company/recruiter accounts can configure SMTP"})
                return
            host = (body.get("host") or "smtp.gmail.com").strip()
            port = int(body.get("port") or 587)
            user = (body.get("user") or "").strip()
            password = (body.get("password") or "").strip()
            if not password:
                existing_cfg = smtp_config()
                if existing_cfg["configured"] and existing_cfg["host"] == host and existing_cfg["user"] == user:
                    password = existing_cfg["password"]
            sender = (body.get("from") or user).strip()
            use_ssl = bool(body.get("useSsl")) or port == 465
            if not host or not user or not password:
                self._send_json(HTTPStatus.BAD_REQUEST, {"error": "SMTP host, email/username, and password/app-password are required"})
                return
            clean_pw = password.replace(" ", "")
            if host == "smtp.gmail.com" and (len(clean_pw) != 16 or not (clean_pw.isalpha() and clean_pw.islower())):
                self._send_json(
                    HTTPStatus.BAD_REQUEST,
                    {"error": "That looks like a regular password rather than a Google App Password. A Google App Password is always 16 lowercase letters (a-z) generated at myaccount.google.com/apppasswords with 2-Step Verification enabled."},
                )
                return
            save_smtp_env(host, port, user, password, sender, use_ssl)
            self._send_json(HTTPStatus.OK, {"ok": True, "smtpConfigured": True, "smtpHost": host, "smtpUser": user})
            return

        if path == "/api/smtp-test":
            if me["role"] not in {"recruiter", "admin"}:
                self._send_json(HTTPStatus.FORBIDDEN, {"error": "Only company/recruiter accounts can send SMTP test emails"})
                return
            to_addr = (body.get("to") or me["email"]).strip()
            status_code, res = send_email_record(
                {
                    "to": to_addr,
                    "event": "application_update",
                    "candidateName": me["name"],
                    "companyId": me["id"],
                    "companyName": "HireTrust",
                    "jobTitle": "SMTP Test",
                    "stage": "Verified",
                    "subject": "HireTrust SMTP Test Email",
                    "body": f"Hi {me['name']},\n\nLive SMTP delivery from HireTrust is working!\n\nRegards,\nHireTrust",
                }
            )
            self._send_json(status_code, res)
            return

        if path == "/api/dev/fastforward":
            for app in db["apps"]:
                app["t"] = int(app.get("t", now_ms())) - 8 * DAY_MS
            check_response_buffers(db)
            save_db(db)
            self._send_json(HTTPStatus.OK, {"ok": True})
            return

        self._send_json(HTTPStatus.NOT_FOUND, {"error": "Unknown API endpoint"})


def main() -> None:
    if "--sync-cloud" in sys.argv[1:]:
        force = "--force" in sys.argv[1:]
        summary = sync_local_to_cloud(force=force)
        print(
            f"Synced {summary['users']} users, {summary['jobs']} jobs, {summary['apps']} apps, "
            f"{summary['resumes']} resumes to {summary['mode']} Cloud DB."
        )
        return
    if _cloud_mode():
        _cloud_bootstrap_once()
    port = int(os.environ.get("PORT", "8000") or 8000)
    bind_host = (os.environ.get("HOST") or ("0.0.0.0" if os.environ.get("PORT") else "127.0.0.1")).strip()
    server = ThreadingHTTPServer((bind_host, port), HireTrustHandler)
    cfg = smtp_config()
    mode = f"SMTP ({cfg['host']}:{cfg['port']})" if cfg["configured"] else "Local Outbox Log (set SMTP_* in .env for live delivery)"
    storage = _cloud_mode() or "local_json"
    print(f"HireTrust running at http://{bind_host}:{port} | Storage: {storage} | Email mode: {mode}")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down HireTrust server.")
        server.server_close()


if __name__ == "__main__":
    main()
