module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Weierstrass coordinate changes on the affine chart

If $c$ takes the equation $W$ to $c\cdot W$, the substitution
$(x,y)\mapsto (u^2 x+r,u^3 y+s u^2 x+t)$ takes points of $c\cdot W$
to points of $W$. We give the transformation formulas for the
polynomial and both of its partial derivatives over any commutative
ring. In particular the substitution preserves nonsingularity.
-/

open _root_.WeierstrassCurve

namespace OAI.AlgebraicGeometry.EllipticCurve.VariableChange

@[expose] public section

section Coordinates

variable {R : Type*} [CommRing R] (c : WeierstrassCurve.VariableChange R)

local notation "u" => (c.u : R)

/-- Original abscissa in terms of the new one. -/
def applyX (x : R) : R := u ^ 2 * x + c.r

/-- Original ordinate in terms of the new coordinates. -/
def applyY (x y : R) : R := u ^ 3 * y + c.s * u ^ 2 * x + c.t

/-- Original slope in terms of the new one. -/
def applySlope (l : R) : R := u * l + c.s

end Coordinates

section Mapping

variable {R S : Type*} [CommRing R] [CommRing S] (c : WeierstrassCurve.VariableChange R)
  (f : R →+* S)

theorem map_applyX (x : R) : f (applyX c x) = applyX (c.map f) (f x) := by
  simp [applyX]

theorem map_applyY (x y : R) : f (applyY c x y) = applyY (c.map f) (f x) (f y) := by
  simp [applyY]

theorem map_applySlope (l : R) : f (applySlope c l) = applySlope (c.map f) (f l) := by
  simp [applySlope]

end Mapping

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : WeierstrassCurve.VariableChange R)

local notation "u" => (c.u : R)

theorem bijective_applySlope : Function.Bijective (applySlope c) :=
  (Equiv.addRight c.s).bijective.comp c.u.mulLeft_bijective

section

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

@[simp]
theorem algHom_applyX (f : A →ₐ[R] B) (x : A) :
    f (applyX (c.baseChange A) x) = applyX (c.baseChange B) (f x) := by
  rw [← WeierstrassCurve.VariableChange.map_baseChange c f]
  exact map_applyX _ f.toRingHom x

@[simp]
theorem algHom_applyY (f : A →ₐ[R] B) (x y : A) :
    f (applyY (c.baseChange A) x y) = applyY (c.baseChange B) (f x) (f y) := by
  rw [← WeierstrassCurve.VariableChange.map_baseChange c f]
  exact map_applyY _ f.toRingHom x y

@[simp]
theorem algHom_applySlope (f : A →ₐ[R] B) (l : A) :
    f (applySlope (c.baseChange A) l) = applySlope (c.baseChange B) (f l) := by
  rw [← WeierstrassCurve.VariableChange.map_baseChange c f]
  exact map_applySlope _ f.toRingHom l

end

theorem bijective_applyX : Function.Bijective (applyX c) :=
  (Equiv.addRight c.r).bijective.comp (c.u ^ 2).mulLeft_bijective

theorem bijective_applyY (x : R) : Function.Bijective (applyY c x) :=
  (Equiv.addRight c.t).bijective.comp
    ((Equiv.addRight _).bijective.comp (c.u ^ 3).mulLeft_bijective)

private theorem mul_of_eq_inv_mul {v : Rˣ} {a b : R}
    (h : a = (v⁻¹ : Rˣ) * b) : (v : R) * a = b := by
  exact (v.inv_mul_eq_iff_eq_mul.mp h.symm).symm

/-- Negating both points of a chord commutes with changing coordinates. -/
theorem neg_applySlope (l : R) :
    -applySlope c l - W.a₁ = applySlope c (-l - (c • W).a₁) := by
  unfold applySlope
  linear_combination mul_of_eq_inv_mul (variableChange_a₁ W c)

private theorem mul_of_eq_inv_pow_mul {v : Rˣ} {n : ℕ} {a b : R}
    (h : a = (↑(v⁻¹) : R) ^ n * b) : (v : R) ^ n * a = b := by
  exact ((v ^ n).inv_mul_eq_iff_eq_mul.mp h.symm).symm

theorem evalEval_polynomial (x y : R) :
    W.toAffine.polynomial.evalEval (applyX c x) (applyY c x y) =
      u ^ 6 * (c • W).toAffine.polynomial.evalEval x y := by
  simp only [Affine.evalEval_polynomial, applyX, applyY, toAffine]
  linear_combination
    -u ^ 5 * x * y * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + u ^ 4 * x ^ 2 * mul_of_eq_inv_pow_mul (variableChange_a₂ W c)
    - u ^ 3 * y * mul_of_eq_inv_pow_mul (variableChange_a₃ W c)
    + u ^ 2 * x * mul_of_eq_inv_pow_mul (variableChange_a₄ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₆ W c)

theorem equation_iff (x y : R) :
    W.toAffine.Equation (applyX c x) (applyY c x y) ↔ (c • W).toAffine.Equation x y := by
  rw [Affine.Equation, evalEval_polynomial, (c.u.isUnit.pow 6).mul_right_eq_zero]
  rfl

theorem negY_applyY (x y : R) :
    W.toAffine.negY (applyX c x) (applyY c x y) =
      applyY c x ((c • W).toAffine.negY x y) := by
  simp only [Affine.negY, applyX, applyY, toAffine]
  linear_combination
    u ^ 2 * x * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₃ W c)

theorem evalEval_polynomialY (x y : R) :
    W.toAffine.polynomialY.evalEval (applyX c x) (applyY c x y) =
      u ^ 3 * (c • W).toAffine.polynomialY.evalEval x y := by
  have h := negY_applyY W c x y
  simp only [Affine.evalEval_polynomialY, Affine.negY, applyX, applyY] at h ⊢
  linear_combination -h

theorem evalEval_polynomialX (x y : R) :
    W.toAffine.polynomialX.evalEval (applyX c x) (applyY c x y) =
      u ^ 3 * (u * (c • W).toAffine.polynomialX.evalEval x y -
        c.s * (c • W).toAffine.polynomialY.evalEval x y) := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, applyX, applyY, toAffine]
  linear_combination
    2 * u ^ 2 * x * mul_of_eq_inv_pow_mul (variableChange_a₂ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₄ W c)
    - u ^ 2 * (u * y - c.s * x) * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + c.s * mul_of_eq_inv_pow_mul (variableChange_a₃ W c)

theorem nonsingular_iff (x y : R) :
    W.toAffine.Nonsingular (applyX c x) (applyY c x y) ↔
      (c • W).toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, equation_iff, evalEval_polynomialX, evalEval_polynomialY,
    Affine.Nonsingular]
  simp only [ne_eq, (c.u.isUnit.pow 3).mul_right_eq_zero]
  by_cases h : (c • W).toAffine.polynomialY.evalEval x y = 0 <;> simp [h]

theorem addX_applyX (x x' ℓ : R) :
    W.toAffine.addX (applyX c x) (applyX c x') (u * ℓ + c.s) =
      applyX c ((c • W).toAffine.addX x x' ℓ) := by
  simp only [Affine.addX, applyX, toAffine]
  linear_combination
    -u * ℓ * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₂ W c)

theorem addY_applyY (x x' y ℓ : R) :
    W.toAffine.addY (applyX c x) (applyX c x') (applyY c x y) (u * ℓ + c.s) =
      applyY c ((c • W).toAffine.addX x x' ℓ) ((c • W).toAffine.addY x x' y ℓ) := by
  rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, addX_applyX, ← negY_applyY]
  congr 1
  unfold applyX applyY
  ring

/-- Invertible affine substitution from the transformed equation to the original one. -/
noncomputable def affineEquiv : (R × R) ≃ (R × R) :=
  (Equiv.ofBijective _ (bijective_applyX c)).prodShear
    (fun x => Equiv.ofBijective _ (bijective_applyY c x))

/-- Evaluate a variable change on a nonsingular point. -/
def mapPoint : (c • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((nonsingular_iff W c x y).mpr h)

theorem bijective_mapPoint : Function.Bijective (mapPoint W c) := by
  let e : (c • W).toAffine.Point ≃ W.toAffine.Point :=
    (Affine.nonsingularPointEquiv _).trans <|
      ((affineEquiv c).subtypeEquiv
        (fun xy => (nonsingular_iff W c xy.1 xy.2).symm)).optionCongr.trans
          (Affine.nonsingularPointEquiv _).symm
  have h : (e : _ → _) = mapPoint W c := by funext P; cases P <;> rfl
  rw [← h]
  exact e.bijective

/-- The substitution restricted to the nonsingular locus, with infinity fixed. -/
noncomputable def pointEquiv : (c • W).toAffine.Point ≃ W.toAffine.Point :=
  Equiv.ofBijective _ (bijective_mapPoint W c)

@[simp] theorem pointEquiv_zero : pointEquiv W c .zero = .zero := rfl

@[simp] theorem pointEquiv_some {x y : R} (h : (c • W).toAffine.Nonsingular x y) :
    pointEquiv W c (.some x y h) =
      .some (applyX c x) (applyY c x y) ((nonsingular_iff W c x y).mpr h) :=
  rfl

@[simp] theorem card_point_smul :
    Nat.card (c • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv W c)

end

end OAI.AlgebraicGeometry.EllipticCurve.VariableChange
