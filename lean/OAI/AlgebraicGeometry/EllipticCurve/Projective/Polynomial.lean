module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.Algebra.MvPolynomial.Irreducibility

/-!
# The homogeneous Weierstrass polynomial

The polynomial is irreducible over a field even for a singular cubic. The line
at infinity has triple contact with the cubic at a smooth point. This argument
also applies after any specialization to a field, without assumptions on its
characteristic.
-/

namespace OAI.AlgebraicGeometry.EllipticCurve.Projective

public section

open WeierstrassCurve MvPolynomial

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Projective R)

theorem polynomial_isHomogeneous : W.polynomial.IsHomogeneous 3 := by
  have X' := fun i : Fin 3 => isHomogeneous_X (R := R) i
  have X2 := fun i : Fin 3 => isHomogeneous_X_pow (R := R) i 2
  exact ((((X2 1).mul (X' _)).add ((((isHomogeneous_C _ _).mul (X' _)).mul (X' _)).mul (X' _))).add
    (((isHomogeneous_C _ _).mul (X' _)).mul (X2 _))).sub
      ((((isHomogeneous_X_pow _ 3).add (((isHomogeneous_C _ _).mul (X2 _)).mul (X' _))).add
        (((isHomogeneous_C _ _).mul (X' _)).mul (X2 _))).add
          ((isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ 3)))

@[simp]
theorem eval_polynomialZ_infinity : eval ![0, 1, 0] W.polynomialZ = 1 := by
  simp [Projective.eval_polynomialZ]

theorem aeval_polynomial_of_Z_eq_zero {A : Type*} [CommRing A] [Algebra R A] (x y : A) :
    aeval ![x, y, 0] W.polynomial = -x ^ 3 := by
  simp [Projective.polynomial]

variable {K : Type*} [Field K]

theorem irreducible_polynomial (W : WeierstrassCurve.Projective K) :
    Irreducible W.polynomial := by
  let g : Fin 3 → Polynomial K := ![Polynomial.X, 1, 0]
  have he : (fun j => (g j).eval 0) = ![0, 1, 0] := by
    funext j
    fin_cases j <;> simp [g]
  apply OAI.Algebra.MvPolynomial.irreducible_of_lt_natTrailingDegree
    (g := g) (n := 1) (i := 2)
  · intro j
    fin_cases j <;> simp [g]
  · rw [aeval_polynomial_of_Z_eq_zero, Polynomial.natTrailingDegree_neg,
      Polynomial.natTrailingDegree_X_pow]
    have := (polynomial_isHomogeneous W).totalDegree_le
    omega
  · rw [he]
    exact (eval_polynomialZ_infinity W).trans_ne one_ne_zero

/-- A nonzero solution on the line at infinity is smooth, even on a singular cubic. -/
theorem nonsingular_of_equation_of_Z_eq_zero [NoZeroDivisors R] {v : Fin 3 → R}
    (h : W.Equation v) (hv : v ≠ 0) (hz : v 2 = 0) : W.Nonsingular v := by
  have hx := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero h hz
  have hy : v 1 ≠ 0 := by
    intro e
    apply hv
    funext i
    fin_cases i
    · exact hx
    · exact e
    · exact hz
  rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
  exact ⟨h, Or.inr (by simpa [hx] using pow_ne_zero 2 hy)⟩

end

end OAI.AlgebraicGeometry.EllipticCurve.Projective
