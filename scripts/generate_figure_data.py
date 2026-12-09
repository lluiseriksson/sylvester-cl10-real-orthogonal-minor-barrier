"""Generate reproducible numerical data for manuscript figures (Haar O(6)/U(6)
distributions of F_Phi, O(7)/O(8) lifting margin scatter, and n=5 summary)."""

from __future__ import annotations

import itertools
import json
from pathlib import Path

import numpy as np

TAO_E = np.array(
    [
        [0, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 2, 2],
        [0, 1, 0, 2, 2, 1],
        [0, 1, 2, 0, 1, 2],
        [0, 2, 2, 1, 0, 1],
        [0, 2, 1, 2, 1, 0],
    ],
    dtype=int,
)
PAIRS6 = list(itertools.combinations(range(6), 2))


def build_Z2_pairs() -> list[tuple[int, int, int, int]]:
    w = np.exp(2j * np.pi / 3.0)
    S6 = (w**TAO_E) / np.sqrt(6.0)
    z_pairs = []
    for r0, r1 in PAIRS6:
        for c0, c1 in PAIRS6:
            d = S6[r0, c0] * S6[r1, c1] - S6[r0, c1] * S6[r1, c0]
            if abs(d) ** 2 < 1e-10:
                z_pairs.append((r0, r1, c0, c1))
    assert len(z_pairs) == 45
    return z_pairs


def eval_F_batch(mats: np.ndarray, z_pairs: list[tuple[int, int, int, int]]) -> np.ndarray:
    r0 = np.array([p[0] for p in z_pairs])
    r1 = np.array([p[1] for p in z_pairs])
    c0 = np.array([p[2] for p in z_pairs])
    c1 = np.array([p[3] for p in z_pairs])
    d = mats[:, r0, c0] * mats[:, r1, c1] - mats[:, r0, c1] * mats[:, r1, c0]
    return np.sum(np.abs(d) ** 2, axis=1)


def sample_haar_O(n: int, count: int, rng: np.random.Generator) -> np.ndarray:
    A = rng.normal(size=(count, n, n))
    Q, R = np.linalg.qr(A)
    signs = np.sign(np.diagonal(R, axis1=1, axis2=2))
    signs[signs == 0] = 1.0
    return Q * signs[:, None, :]


def sample_haar_U(n: int, count: int, rng: np.random.Generator) -> np.ndarray:
    A = rng.normal(size=(count, n, n)) + 1j * rng.normal(size=(count, n, n))
    Q, R = np.linalg.qr(A)
    diag = np.diagonal(R, axis1=1, axis2=2)
    phases = diag / np.abs(diag)
    return Q * phases[:, None, :]


def main() -> None:
    rng = np.random.default_rng(20261209)
    z_pairs = build_Z2_pairs()

    # 1. 20,000 Haar O(6) and 20,000 Haar U(6) samples
    O6 = sample_haar_O(6, 20000, rng)
    U6 = sample_haar_U(6, 20000, rng)
    fO = eval_F_batch(O6, z_pairs)
    fU = eval_F_batch(U6, z_pairs)

    bins = np.linspace(0.0, 5.0, 51)  # bin width 0.1
    hO, _ = np.histogram(fO, bins=bins, density=True)
    hU, _ = np.histogram(fU, bins=bins, density=True)
    centers = 0.5 * (bins[:-1] + bins[1:])

    # 2. Exact unitary geodesic from I_6 to S_6 in U(6) via Schur decomposition S_6 = Q T Q^*
    from scipy.linalg import schur
    w = np.exp(2j * np.pi / 3.0)
    S6 = (w**TAO_E) / np.sqrt(6.0)
    T_mat, Q_mat = schur(S6, output="complex")
    assert np.allclose(Q_mat.conj().T @ Q_mat, np.eye(6), atol=1e-12)
    assert np.allclose(T_mat, np.diag(np.diag(T_mat)), atol=1e-12)
    angles = np.angle(np.diag(T_mat))
    ts = np.linspace(0.0, 1.0, 41)
    path_F = []
    for t in ts:
        Ut = Q_mat @ np.diag(np.exp(1j * t * angles)) @ Q_mat.conj().T
        assert np.allclose(Ut.conj().T @ Ut, np.eye(6), atol=1e-12)
        path_F.append(float(eval_F_batch(Ut[None, :, :], z_pairs)[0]))
    assert abs(path_F[0] - 5.0) < 1e-12 and abs(path_F[-1] - 0.0) < 1e-12

    # 3. Lifting curve for O(7) (perturbing O_min (+) 1 by small rotations mixing row 6 into 0..5)
    # Use O_min = swap(0,1) in O(6) where F_Phi = 1.0 exactly!
    O_base = np.eye(7)
    O_base[0, 0] = 0.0; O_base[1, 1] = 0.0; O_base[0, 1] = 1.0; O_base[1, 0] = 1.0
    eps_grid = []
    f6_grid = []
    lift5_grid = []
    bound_grid = []
    for theta in np.linspace(0.0, np.pi / 2.0, 31):
        # Mix coordinate 0 and coordinate 6:
        R = np.eye(7)
        c, s = np.cos(theta), np.sin(theta)
        R[0, 0] = c; R[6, 6] = c; R[0, 6] = -s; R[6, 0] = s
        O7 = R @ O_base
        eps = float(1.0 - O7[6, 6] ** 2)
        f6 = float(eval_F_batch(O7[None, :6, :6], z_pairs)[0])
        eps_grid.append(round(eps, 6))
        f6_grid.append(round(f6, 6))
        lift5_grid.append(round(f6 + 5.0 * eps, 6))
        bound_grid.append(0.5)

    out = {
        "n_samples": 20000,
        "O6_stats": {
            "min": float(np.min(fO)),
            "max": float(np.max(fO)),
            "mean": float(np.mean(fO)),
            "std": float(np.std(fO)),
            "frac_below_1": float(np.mean(fO < 1.0)),
        },
        "U6_stats": {
            "min": float(np.min(fU)),
            "max": float(np.max(fU)),
            "mean": float(np.mean(fU)),
            "std": float(np.std(fU)),
            "frac_below_1": float(np.mean(fU < 1.0)),
        },
        "hist_centers": [round(float(x), 4) for x in centers],
        "hist_O6_density": [round(float(x), 5) for x in hO],
        "hist_U6_density": [round(float(x), 5) for x in hU],
        "geodesic_I6_to_S6": {
            "t": [round(float(x), 4) for x in ts],
            "F_Phi": [round(float(x), 6) for x in path_F],
        },
        "O7_lifting_curve": {
            "eps": eps_grid,
            "F_Phi_O6_block": f6_grid,
            "F_lift_M5": lift5_grid,
            "lower_bound": bound_grid,
        },
    }
    out_path = Path(__file__).resolve().parents[1] / "data" / "fig_data.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path}")
    print("O6_stats:", out["O6_stats"])
    print("U6_stats:", out["U6_stats"])
    print("Geodesic F_Phi(t=0, 0.5, 1):", path_F[0], path_F[20], path_F[-1])
    print("O7 min F_lift_M5:", min(lift5_grid), "min F_Phi_O6_block:", min(f6_grid))


if __name__ == "__main__":
    main()
