"""Pytest suite for exact zero-float symbolic verification."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_clean() -> None:
    vzf.audit_zero_float_ast(ROOT / "scripts" / "verify_zero_float.py")


def test_tao_S6_and_sylvester_bijection() -> None:
    Z2, H3_pairs = vzf.verify_tao_S6_and_sylvester()
    assert Z2.shape == (15, 15)
    assert len(H3_pairs) == 10


def test_U6_conservation_identity() -> None:
    Z2, H3_pairs = vzf.verify_tao_S6_and_sylvester()
    vzf.verify_conservation_identity_U6(Z2, H3_pairs)


def test_720_permutation_dichotomy() -> None:
    Z2, H3_pairs = vzf.verify_tao_S6_and_sylvester()
    vzf.verify_720_permutations(Z2, H3_pairs)


def test_spin6_and_cl10_dirac_algebra() -> None:
    _, H3_pairs = vzf.verify_tao_S6_and_sylvester()
    vzf.verify_spin6_and_cl10(H3_pairs)


def test_n4_rational_witness_escapes_M4() -> None:
    vzf.verify_n4_rational_witness()
