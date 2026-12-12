module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import OAI.LinearAlgebra.Determinant.Jacobi

/-! # Newton identities from Jacobi's determinant formula -/

public section

namespace OAI.LinearAlgebra.Determinant

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

open PowerSeries

lemma derivative_charpolyRev (A : Matrix I I R) :
    derivative (R := R) (A.charpolyRev : PowerSeries R) =
      - (A.charpolyRev : PowerSeries R) * mk (fun n => (A ^ (n + 1)).trace) := by
  let B := A.map (C : R →+* PowerSeries R)
  let M := 1 - (X : PowerSeries R) • B
  let L := Matrix.of (fun i j : I => mk (fun n => (A ^ (n + 1)) i j))
  have h : M * L = B := by
    rw [show M = _ from rfl, sub_mul, one_mul, smul_mul_assoc]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
    cases n with
    | zero => simp [L, B]
    | succ n =>
      rw [coeff_succ_X_mul, Matrix.mul_apply, map_sum]
      simp [L, B, coeff_C_mul, pow_succ', Matrix.mul_apply]
  have lc : L.trace = mk (fun n => (A ^ (n + 1)).trace) := by
    ext; simp [L, Matrix.trace]
  have d : M.map (derivative (R := R)) = -B := by
    ext i j : 2
    simp [M, B, Matrix.one_apply, apply_ite (derivative (R := R))]
  have det : (A.charpolyRev : PowerSeries R) = M.det := by
    change Polynomial.coeToPowerSeries.ringHom A.charpolyRev = _
    unfold M
    rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
    congr 2
    ext i j : 2
    simp [B]
    exact mul_comm ..
  rw [det, jacobi, d, ← h, mul_neg, ← mul_assoc, Matrix.adjugate_mul,
    smul_mul_assoc, one_mul, Matrix.trace_neg, Matrix.trace_smul, lc, neg_mul, smul_eq_mul]

lemma newton (A : Matrix I I R) (n : ℕ) :
    A.charpolyRev.coeff (n + 1) * ((n + 1 : ℕ) : R) =
      - ∑ ij ∈ Finset.antidiagonal n,
        A.charpolyRev.coeff ij.1 * (A ^ (ij.2 + 1)).trace := by
  simpa [coeff_derivative, neg_mul, coeff_mul] using
    congrArg (coeff n) (derivative_charpolyRev A)

end OAI.LinearAlgebra.Determinant
