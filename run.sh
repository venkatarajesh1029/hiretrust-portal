#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
PORT_NUM="${PORT:-8000}"

stop_port() {
  local p="$1"
  if command -v lsof >/dev/null 2>&1; then
    local pids
    pids="$(lsof -ti tcp:"$p" || true)"
    if [ -n "$pids" ]; then
      echo "Stopping previous process on port $p (PID: $pids)..."
      kill $pids 2>/dev/null || true
      sleep 0.5
    fi
  fi
}

if [ "${1:-}" = "--lb" ]; then
  stop_port "$PORT_NUM"
  stop_port 8001
  stop_port 8002
  PORT=8001 python3 server.py &
  P1=$!
  PORT=8002 python3 server.py &
  P2=$!
  trap 'kill $P1 $P2 2>/dev/null || true' EXIT INT TERM
  sleep 0.6
  echo "Starting Load-Balanced HireTrust (8001 + 8002) at http://127.0.0.1:${PORT_NUM} ..."
  LB_PORT="$PORT_NUM" BACKENDS="127.0.0.1:8001,127.0.0.1:8002" python3 lb.py
else
  stop_port "$PORT_NUM"
  echo "Starting HireTrust at http://127.0.0.1:${PORT_NUM} ..."
  exec python3 server.py
fi
