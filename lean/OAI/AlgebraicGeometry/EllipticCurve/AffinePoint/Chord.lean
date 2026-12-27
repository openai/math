module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Identities for a chord of a Weierstrass cubic

At an intersection with the chord, the derivative along the chord is the negative
product of the two differences of abscissas. The formulas include the tangent case.
-/

namespace OAI.AlgebraicGeometry.EllipticCurve.AffinePoint

@[expose] public noncomputable section

open _root_.WeierstrassCurve Affine

variable {R S : Type*} [CommRing R] [CommRing S]

/-- First coordinate of the gradient of the affine Weierstrass equation. -/
abbrev evalPartialX (W : Affine R) (x y : R) : R :=
  Polynomial.evalEval x y W.polynomialX

/-- Second coordinate of the gradient of the affine Weierstrass equation. -/
abbrev evalPartialY (W : Affine R) (x y : R) : R :=
  Polynomial.evalEval x y W.polynomialY

theorem evalPartialX_map (W : Affine R) (x y : R) (f : R →+* S) :
    evalPartialX (W.map f) (f x) (f y) = f (evalPartialX W x y) := by
  simp [evalPartialX, evalEval_polynomialX, map_ofNat]

theorem evalPartialY_map (W : Affine R) (x y : R) (f : R →+* S) :
    evalPartialY (W.map f) (f x) (f y) = f (evalPartialY W x y) := by
  simp [evalPartialY, evalEval_polynomialY, map_ofNat]

theorem nonsingular_iff_partial (W : Affine R) (x y : R) :
    W.Nonsingular x y ↔ W.Equation x y ∧
      (evalPartialX W x y ≠ 0 ∨ evalPartialY W x y ≠ 0) := Iff.rfl

open _root_.Polynomial in
theorem eval_derivative_addPolynomial (W : Affine R) (x y l u : R) :
    (derivative (W.addPolynomial x y l)).eval u =
      evalPartialX W u (l * (u - x) + y) + l * evalPartialY W u (l * (u - x) + y) := by
  rw [addPolynomial_eq, Cubic.toPoly]
  simp [evalPartialX, evalPartialY, evalEval_polynomialX, evalEval_polynomialY, derivative_pow]
  ring

open _root_.Polynomial in
/-- Factorization of the intersection polynomial can be tested at a single
abscissa `x`. The three conditions give the value at `x`, the sum of the
roots, and the derivative at `x`. They use no division, even if roots coincide. -/
theorem addPolynomial_eq_prod_iff (W : Affine R) (x y l u z : R) :
    W.addPolynomial x y l = -((X - C x) * (X - C u) * (X - C z)) ↔
      W.Equation x y ∧ W.addX x u l = z ∧
        evalPartialX W x y + l * evalPartialY W x y = -((x - u) * (x - z)) := by
  unfold evalPartialX evalPartialY
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    Cubic.mk.injEq, equation_iff, addX, evalEval_polynomialX, evalEval_polynomialY]
  constructor
  · rintro ⟨-, hb, hc, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination -x ^ 2 * hb - x * hc - hd
    · linear_combination -hb
    · linear_combination -2 * x * hb - hc
  · rintro ⟨he, hsum, hd⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · linear_combination -hsum
    · linear_combination 2 * x * hsum - hd
    · linear_combination -he + x * hd - x ^ 2 * hsum

open _root_.Polynomial in
/-- Derivative along a chord in terms of all three intersections, counted
with multiplicity. This holds at every point of the line. -/
theorem directionalDerivative_of_addPolynomial_eq_prod {W : Affine R} {x y l u z : R}
    (h : W.addPolynomial x y l = -((X - C x) * (X - C u) * (X - C z))) (r : R) :
    evalPartialX W r (l * (r - x) + y) + l * evalPartialY W r (l * (r - x) + y) =
      -((r - x) * (r - u) + (r - x) * (r - z) + (r - u) * (r - z)) := by
  rw [← eval_derivative_addPolynomial, h]
  simp only [map_neg, derivative_mul, map_sub, derivative_X, derivative_C, sub_zero,
    one_mul, mul_one, eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

variable {K : Type*} [Field K] [DecidableEq K]

open _root_.Polynomial in
theorem exists_chord (W : Affine K) {x y u v : K} (h : W.Nonsingular x y)
    (h' : W.Nonsingular u v)
    (hne : Point.some x y h + Point.some u v h' ≠ 0) :
    ∃ (l z t : K) (hz : W.Nonsingular z t),
      -(Point.some x y h + Point.some u v h') = Point.some z t hz ∧
      l ^ 2 = ((z + u) + x + W.a₂) - W.a₁ * l ∧
      evalPartialX W z t + l * evalPartialY W z t = -((z - x) * (z - u)) ∧
      evalPartialX W x y + l * evalPartialY W x y = -((x - u) * (x - z)) ∧
      y - v = l * (x - u) := by
  have hv : ¬(x = u ∧ y = W.negY u v) :=
    fun ⟨hx, hy⟩ => hne (Point.add_of_Y_eq hx hy)
  let l := W.slope x u y v
  let z := W.addX x u l
  let t := W.negAddY x u y l
  have d := directionalDerivative_of_addPolynomial_eq_prod
    (x := x) (y := y) (l := l) (z := z) (W := W) (u := u)
    (addPolynomial_slope h.1 h'.1 hv)
  refine ⟨l, z, t, nonsingular_negAdd h h' hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Point.add_some hv, Point.neg_some, Point.some.injEq]
    exact ⟨rfl, by rw [addY, negY_negY]⟩
  · simp only [z, addX]
    ring
  · have h0 := d z
    simp only [sub_self, mul_zero, add_zero] at h0
    exact h0
  · simpa only [sub_self, mul_zero, zero_mul, zero_add] using d x
  · by_cases hx : x = u
    · have hy := Y_eq_of_Y_ne h.1 h'.1 hx (fun h => hv ⟨hx, h⟩)
      rw [hy, hx, sub_self, sub_self, mul_zero]
    · dsimp [l]
      rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

end

end OAI.AlgebraicGeometry.EllipticCurve.AffinePoint
