# HireTrust – Job Portal Directory

A full-stack job marketplace with candidate & recruiter dashboards, interactive Resume Builder with auto-parsing (`PDF`/`DOCX`/`TXT`), refundable escrow deposits (simulated Razorpay test-mode Card & UPI checkout), Razorpay test-mode subscriptions, AI Credits & priority matching, AI Assistant, hiring pipeline tracking, and backend SMTP email delivery.

## Tech Stack & Architecture
- **Frontend**: HTML5, CSS3 (Grid/Flexbox, light/dark mode, 3D tilt, zoom & search animations), Vanilla JavaScript (`index.html`)
- **Backend**: Python 3 standard library (`server.py` — `ThreadingHTTPServer`, `smtplib`, `ssl`, `json`, `hashlib`, `hmac`, `fcntl`)
- **Load Balancing & Scaling**: Included round-robin reverse proxy `lb.py` (with `/api/health` failover & edge rate limiting), stateless HMAC-SHA256 signed cookies, `fcntl.flock` atomic JSON storage, and `nginx.conf.example`
- **Security**:
  - **PBKDF2-HMAC-SHA256** salted password hashing (`200,000` iterations, auto-migrating any legacy plaintext passwords)
  - **Sliding-window Rate Limiting** (`429 Retry-After`: `15/min` on auth, `25/min` on AI/email/parse, `180/min` API) + **Brute-force Login Lockout** (`5` failed attempts -> `5m` lockout)
  - **DoS & Slowloris Shields**: `10s` socket read timeout, strict request body size caps (`413`), concurrency semaphore (`503`), CSRF `Origin`/`Referer` verification (`403`), security response headers (`CSP`, `X-Frame-Options: DENY`, `X-Content-Type-Options: nosniff`), and strict static-file whitelisting
- **Storage**: File-locked atomic JSON files (`data/db.json`, `data/email_outbox.json`, `data/resumes/`)

## Quick Start (Mac / Linux)
Single-node mode:
```bash
cd hiretrust-portal
./run.sh
```
Load-balanced multi-worker mode (`8001` + `8002` behind `lb.py` on port `8000`):
```bash
cd hiretrust-portal
./run.sh --lb
```
Then open **http://127.0.0.1:8000** in your browser.

## Demo Accounts (Password: `demo1234`)
- **Recruiter**: `recruiter@demo.com` (Acme Tech)
- **Candidate**: `cand@demo.com` (Riya Sharma) or `priya@demo.com` (Priya Nair — Premium)
