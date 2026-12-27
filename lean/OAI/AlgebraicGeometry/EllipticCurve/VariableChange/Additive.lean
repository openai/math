module

public import OAI.AlgebraicGeometry.EllipticCurve.VariableChange.Affine

/-!
# Change of variables and the group law

The affine substitution for a Weierstrass change of variables
induces an isomorphism of the groups of smooth points. The chord
and tangent formulas apply even when the discriminant vanishes.
-/

namespace OAI.AlgebraicGeometry.EllipticCurve.VariableChange

@[expose] public noncomputable section

open _root_.WeierstrassCurve

section GroupLaw

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
  (c : WeierstrassCurve.VariableChange K)

theorem slope_applyY {x y x' y' : K}
    (h : (c • W).toAffine.Equation x y) (h' : (c • W).toAffine.Equation x' y')
    (hne : ¬(x = x' ∧ y = (c • W).toAffine.negY x' y')) :
    W.toAffine.slope (applyX c x) (applyX c x') (applyY c x y) (applyY c x' y') =
      (c.u : K) * (c • W).toAffine.slope x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ (c • W).toAffine.negY x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h h' rfl hy
    have hd : (c • W).toAffine.polynomialY.evalEval x y ≠ 0 := by
      rw [show (c • W).toAffine.polynomialY.evalEval x y =
        y - (c • W).toAffine.negY x y by rw [Affine.evalEval_polynomialY, Affine.negY]; ring]
      exact sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl (by
        rw [negY_applyY]
        exact (bijective_applyY c _).1.ne hy),
      Affine.slope_of_Y_ne_eq_evalEval rfl hy, evalEval_polynomialX, evalEval_polynomialY]
    field_simp
    ring
  · rw [Affine.slope_of_X_ne ((bijective_applyX c).1.ne hx), Affine.slope_of_X_ne hx,
      show applyX c x - applyX c x' = (c.u : K) ^ 2 * (x - x') by unfold applyX; ring]
    have := sub_ne_zero.mpr hx
    unfold applyY
    field_simp
    ring

theorem pointEquiv_add (P Q : (c • W).toAffine.Point) :
    pointEquiv W c (P + Q) = pointEquiv W c P + pointEquiv W c Q := by
  have hz : pointEquiv W c 0 = 0 := rfl
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, hz, zero_add, zero_add]
  rcases Q with _ | ⟨x', y', h'⟩
  · rw [← Affine.Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = (c • W).toAffine.negY x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Affine.Point.add_of_Y_eq rfl he, hz, pointEquiv_some, pointEquiv_some,
      Affine.Point.add_of_Y_eq rfl (by rw [negY_applyY, he])]
  rw [Affine.Point.add_some he, pointEquiv_some, pointEquiv_some, pointEquiv_some,
    Affine.Point.add_some, Affine.Point.some.injEq,
    slope_applyY W c h.1 h'.1 he, addX_applyX, addY_applyY]
  · exact ⟨rfl, rfl⟩
  · rw [negY_applyY]
    rintro ⟨hx, hy⟩
    obtain rfl := (bijective_applyX c).1 hx
    exact he ⟨rfl, (bijective_applyY c _).1 hy⟩

/-- A change of variables preserves the group law on the nonsingular points. -/
def pointAddEquiv : (c • W).toAffine.Point ≃+ W.toAffine.Point where
  toEquiv := pointEquiv W c
  map_add' := pointEquiv_add W c

/-- Specialization to an elliptic equation. The argument order preserves the type of
the change-of-variables equivalence used in existing results on elliptic curves. -/
abbrev pointAddEquivOfIsElliptic {F : Type*} [Field F] (E : WeierstrassCurve F)
    (v : WeierstrassCurve.VariableChange F) [E.IsElliptic] [DecidableEq F] :
    (v • E).toAffine.Point ≃+ E.toAffine.Point :=
  pointAddEquiv E v

end GroupLaw

variable {K : Type*} [Field K] [DecidableEq K] {W V : WeierstrassCurve K}
  (v : WeierstrassCurve.VariableChange K) (e : v • W = V)

/-- Equivalence on points in the direction given by the affine substitution for `v`. -/
def pointAddEquivOfEq : V.toAffine.Point ≃+ W.toAffine.Point :=
  e ▸ pointAddEquiv W v

@[simp]
theorem pointAddEquivOfEq_some {x y : K} (h : V.toAffine.Nonsingular x y) :
    pointAddEquivOfEq v e (.some x y h) =
      .some (applyX v x) (applyY v x y) ((nonsingular_iff W v x y).mpr (e.symm ▸ h)) := by
  subst V
  rfl

end

end OAI.AlgebraicGeometry.EllipticCurve.VariableChange
