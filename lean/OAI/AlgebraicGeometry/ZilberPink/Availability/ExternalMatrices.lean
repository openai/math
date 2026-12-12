module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Standard
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-! Externalize standard-price matrices. -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Matrix Nonstandard FlagGeneration.GrowthBounds

lemma price_mat : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (A : iMat ℚ I J) {d : ★ℕ},
    Standard d → ☆(HeightBound.withinBound .two d A) →
    ∃ B : Matrix I J ℚ, asMat ℚ I J A = B.map (Rat.castHom (★ℚ)) := by
  eventually M =>
  intro I J _ _ A d s h
  have u (i : I) (j : J) : ∃ q : ℚ, (q : ★ℚ) = asMat ℚ I J A i j :=
    ‡HeightBound.standard_rat s (by rw [asMat_apply]; transfer [h]; exact h _ _)
  choose B e using u
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩

lemma price_gl : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (g : iGL ℚ I) {d : ★ℕ}, Standard d → ☆(HeightBound.withinBound .two d g) →
    ∃ r : GL I ℚ, asGL ℚ I g = r.map (Rat.castHom (★ℚ)) := by
  eventually M =>
  intro I _ _ _ g d s h
  obtain ⟨A,e⟩ := ‡price_mat I I ✧g.val s (by transfer [h]; exact h.1)
  rw [← ‡(asGL_val ℚ) I g] at e
  have u : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (Rat.castHom (★ℚ)),
      (Rat.castHom (★ℚ)).map_det, ← Matrix.isUnit_iff_isUnit_det]
    change IsUnit (A.map _)
    rw [← e]
    exact Units.isUnit _
  exact ⟨u.unit,Units.ext e⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
