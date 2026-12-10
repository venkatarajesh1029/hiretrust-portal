#!/usr/bin/env python3
"""HireTrust Round-Robin Load Balancer & Edge DDoS/Rate-Limit Reverse Proxy (stdlib only)."""

from __future__ import annotations

import itertools
import json
import os
import threading
import time
from collections import deque
from http import HTTPStatus
from http.client import HTTPConnection, HTTPException
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

BACKENDS = [
    b.strip()
    for b in os.environ.get("BACKENDS", "127.0.0.1:8001,127.0.0.1:8002").split(",")
    if ":" in b
]
LB_PORT = int(os.environ.get("LB_PORT", os.environ.get("PORT", "8000")) or 8000)
MAX_BODY_BYTES = 4_500_000
EDGE_RATE_LIMIT = 240
EDGE_WINDOW_SEC = 60

HEALTH_LOCK = threading.Lock()
HEALTHY = {b: True for b in BACKENDS}
RR_CYCLE = itertools.cycle(BACKENDS)
RATE_LOCK = threading.Lock()
RATE_LOG: dict[str, deque] = {}
CONN_SEM = threading.BoundedSemaphore(256)
STATS_LOCK = threading.Lock()
REQ_COUNT = 0


def edge_rate_ok(ip: str) -> tuple[bool, int]:
    now_t = time.monotonic()
    cutoff = now_t - EDGE_WINDOW_SEC
    with RATE_LOCK:
        q = RATE_LOG.setdefault(ip, deque())
        while q and q[0] < cutoff:
            q.popleft()
        if len(q) >= EDGE_RATE_LIMIT:
            return False, max(1, int(EDGE_WINDOW_SEC - (now_t - q[0])))
        q.append(now_t)
        return True, 0


def probe_backends() -> None:
    while True:
        for b in BACKENDS:
            host, port_s = b.rsplit(":", 1)
            alive = False
            try:
                conn = HTTPConnection(host, int(port_s), timeout=2.5)
                conn.request("GET", "/api/health")
                resp = conn.getresponse()
                resp.read()
                alive = resp.status == 200
                conn.close()
            except Exception:
                alive = False
            with HEALTH_LOCK:
                HEALTHY[b] = alive
        time.sleep(5)


def pick_backends() -> list[str]:
    if not BACKENDS:
        return []
    with HEALTH_LOCK:
        start = next(RR_CYCLE)
        idx = BACKENDS.index(start)
        ordered = BACKENDS[idx:] + BACKENDS[:idx]
        healthy = [b for b in ordered if HEALTHY.get(b, True)]
        unhealthy = [b for b in ordered if not HEALTHY.get(b, True)]
    return healthy + unhealthy


class LoadBalancerHandler(BaseHTTPRequestHandler):
    server_version = "HireTrustLB/2.0"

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
            cf_ip = (self.headers.get("CF-Connecting-IP") or "").strip()
            if cf_ip:
                return cf_ip
            xff = (self.headers.get("X-Forwarded-For") or "").split(",")[0].strip()
            if xff:
                return xff
        return peer

    def _forward(self, method: str) -> None:
        global REQ_COUNT
        if not CONN_SEM.acquire(blocking=False):
            self.send_error(HTTPStatus.SERVICE_UNAVAILABLE, "Load balancer overloaded")
            return
        try:
            ip = self._client_ip()
            ok, retry = edge_rate_ok(ip)
            if not ok:
                raw = json.dumps({"error": f"Edge rate limit exceeded. Retry in {retry}s."}).encode("utf-8")
                self.send_response(HTTPStatus.TOO_MANY_REQUESTS)
                self.send_header("Content-Type", "application/json")
                self.send_header("Retry-After", str(retry))
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)
                return

            if method == "GET" and self.path == "/lb-status":
                with HEALTH_LOCK:
                    h_snap = dict(HEALTHY)
                with STATS_LOCK:
                    cnt = REQ_COUNT
                raw = json.dumps({"ok": True, "algorithm": "round-robin", "backends": h_snap, "requestsForwarded": cnt}).encode("utf-8")
                self.send_response(HTTPStatus.OK)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(raw)))
                self.end_headers()
                self.wfile.write(raw)
                return

            length = int(self.headers.get("Content-Length", "0") or 0)
            if length < 0 or length > MAX_BODY_BYTES:
                self.send_error(HTTPStatus.REQUEST_ENTITY_TOO_LARGE, "Payload too large")
                return
            body = self.rfile.read(length) if length else b""

            fwd_headers = {}
            for k, v in self.headers.items():
                if k.lower() in {"connection", "keep-alive", "transfer-encoding", "proxy-connection"}:
                    continue
                fwd_headers[k] = v
            prev_xff = self.headers.get("X-Forwarded-For", "").strip()
            real_ip = ip if ip not in {"127.0.0.1", "::1"} else ((getattr(self, "client_address", None) or ("127.0.0.1", 0))[0])
            fwd_headers["X-Forwarded-For"] = prev_xff or real_ip
            if self.headers.get("Host"):
                fwd_headers["X-Forwarded-Host"] = self.headers["Host"]

            last_err = None
            for target in pick_backends():
                host, port_s = target.rsplit(":", 1)
                try:
                    conn = HTTPConnection(host, int(port_s), timeout=15)
                    conn.request(method, self.path, body=body, headers=fwd_headers)
                    resp = conn.getresponse()
                    resp_body = resp.read()
                    self.send_response(resp.status)
                    for hk, hv in resp.getheaders():
                        if hk.lower() in {"transfer-encoding", "connection", "content-length", "server"}:
                            continue
                        self.send_header(hk, hv)
                    self.send_header("Content-Length", str(len(resp_body)))
                    self.send_header("X-HireTrust-Upstream", target)
                    self.end_headers()
                    self.wfile.write(resp_body)
                    conn.close()
                    with HEALTH_LOCK:
                        HEALTHY[target] = True
                    with STATS_LOCK:
                        REQ_COUNT += 1
                    return
                except (OSError, HTTPException) as exc:
                    last_err = exc
                    with HEALTH_LOCK:
                        HEALTHY[target] = False

            raw = json.dumps({"error": f"All backend servers unavailable: {last_err}"}).encode("utf-8")
            self.send_response(HTTPStatus.BAD_GATEWAY)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
        finally:
            CONN_SEM.release()

    def do_GET(self) -> None:
        self._forward("GET")

    def do_POST(self) -> None:
        self._forward("POST")


def main() -> None:
    threading.Thread(target=probe_backends, daemon=True).start()
    srv = ThreadingHTTPServer(("127.0.0.1", LB_PORT), LoadBalancerHandler)
    print(f"HireTrust Load Balancer at http://127.0.0.1:{LB_PORT} -> {', '.join(BACKENDS)}")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down HireTrust Load Balancer.")
        srv.server_close()


if __name__ == "__main__":
    main()
