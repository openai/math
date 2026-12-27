module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

/-!
# Homogeneous coordinates of a Weierstrass point

An affine point has a preferred vector of homogeneous coordinates. At
infinity its $Y$-coordinate is one, and at every finite point its
$Z$-coordinate is one. The vector represents the projective class
given by `fromAffine`.

Over any nontrivial commutative ring, two such vectors lie in the same
unit orbit exactly when the affine points are equal.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.EllipticCurve

open WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R}

/-- The normalized vector representing an affine Weierstrass point. -/
def homogeneousCoordinates : W.toAffine.Point → (Fin 3 → R)
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]

@[simp]
theorem homogeneousCoordinates_zero :
    homogeneousCoordinates (0 : W.toAffine.Point) = ![0, 1, 0] := rfl

@[simp]
theorem homogeneousCoordinates_some {x y : R} (h : W.toAffine.Nonsingular x y) :
    homogeneousCoordinates (.some x y h) = ![x, y, 1] := rfl

variable [Nontrivial R]

/-- Conversion to projective coordinates takes the unit orbit of this vector. -/
theorem fromAffine_point (P : W.toAffine.Point) :
    (Point.fromAffine P).point = ⟦homogeneousCoordinates P⟧ := by
  cases P <;> rfl

theorem nonsingular_homogeneousCoordinates (P : W.toAffine.Point) :
    W.toProjective.Nonsingular (homogeneousCoordinates P) := by
  rw [← nonsingularLift_iff, ← fromAffine_point]
  exact (Point.fromAffine P).nonsingular

/-- There is a coordinate normalized to one that is determined by whether
$Z$ vanishes. -/
theorem exists_normalizing_coordinate (P : W.toAffine.Point) :
    ∃ i, ∀ Q : W.toAffine.Point,
      (homogeneousCoordinates P 2 = 0 ↔ homogeneousCoordinates Q 2 = 0) →
        homogeneousCoordinates Q i = 1 := by
  cases P with
  | zero =>
    refine ⟨1, fun Q h => ?_⟩
    cases Q with
    | zero => rfl
    | some => exact (one_ne_zero (h.mp rfl)).elim
  | some =>
    refine ⟨2, fun Q h => ?_⟩
    cases Q with
    | zero => exact (one_ne_zero (h.mpr rfl)).elim
    | some => rfl

@[simp]
theorem homogeneousCoordinates_equiv_iff {P Q : W.toAffine.Point} :
    homogeneousCoordinates P ≈ homogeneousCoordinates Q ↔ P = Q := by
  constructor
  · intro h
    have hz := Z_eq_zero_of_equiv h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some => exact (one_ne_zero (hz.mp rfl)).elim
    | some x y =>
      cases Q with
      | zero => exact (one_ne_zero (hz.mpr rfl)).elim
      | some z w =>
        have hv : ![x, y, 1] = ![z, w, 1] :=
          (equiv_iff_eq_of_Z_eq' (P := ![x, y, 1]) (Q := ![z, w, 1]) rfl
            (Submonoid.one_mem _)).mp h
        have hx : x = z := congrFun hv 0
        have hy : y = w := congrFun hv 1
        subst z w
        rfl
  · rintro rfl
    rfl

/-- An affine point is determined by its vector. -/
theorem homogeneousCoordinates_injective :
    Function.Injective (homogeneousCoordinates (W := W)) := by
  intro P Q h
  rw [← homogeneousCoordinates_equiv_iff, h]

/-- The affine point embeds in the projective point set over a ring. -/
theorem fromAffine_injective :
    Function.Injective (Point.fromAffine (W' := W.toProjective)) := by
  intro P Q h
  have e := congrArg Point.point h
  rw [fromAffine_point, fromAffine_point] at e
  exact homogeneousCoordinates_equiv_iff.mp (Quotient.exact e)

section

open WeierstrassCurve WeierstrassCurve.Projective

variable {K : Type*} [Field K] {W : WeierstrassCurve K}

/-- The homogeneous cubic is the affine cone over the normalized Weierstrass points.
This includes the zero vector. -/
theorem equation_iff_exists_smul_homogeneousCoordinates [W.IsElliptic] (p : Fin 3 → K) :
    W.toProjective.Equation p ↔
      ∃ P : W.toAffine.Point, ∃ c : K, c • homogeneousCoordinates P = p := by
  constructor
  · intro h
    by_cases hz : p 2 = 0
    · refine ⟨.zero, p 1, ?_⟩
      have hx := X_eq_zero_of_Z_eq_zero h hz
      ext i; fin_cases i <;> simp [homogeneousCoordinates, hx, hz]
    · have h' := Affine.equation_iff_nonsingular.mp ((equation_of_Z_ne_zero hz).mp h)
      refine ⟨.some _ _ h', p 2, ?_⟩
      ext i; fin_cases i <;> simp [homogeneousCoordinates, mul_div_cancel₀ _ hz]
  · rintro ⟨P, c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, equation_iff]
      simp
    · exact (equation_smul _ (isUnit_iff_ne_zero.mpr hc)).mpr
        (nonsingular_homogeneousCoordinates P).1

end

end OAI.AlgebraicGeometry.EllipticCurve
