module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.LogRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Asymptotic

/-!
# Rank shrinking in price estimates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
open CategoryTheory BSD.Log BSD.P5

theorem CostShrink.canShrink {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {X Y : C} {f : X ⟶ Y} {r : ℝ} (h : CostShrink f r) :
    CanShrink f r := by
  intro s b p
  obtain ⟨hb,le⟩ := price_iff_ocost.mp p
  have := h.nonneg
  rw [price_iff_ocost, ENNReal.ofReal_add hb (by positivity)]
  exact ⟨by positivity, (by simpa using h.shrink s s :
    ocost f 0 ≤ ocost f s + _).trans (by gcongr)⟩

namespace Ban

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem canShrink {X Y : Ban 𝕜 P} (h : X.Finite) (f : X ⟶ Y) :
    CanShrink f (arrowRank f) :=
  (costRank h f).toCostShrink.canShrink

theorem canShrink_evalRaw {W : Ban 𝕜 P} (h : W.Finite)
    {R : Type*} [Ring R] (ρ : R →+* End W) {X Y : Raw R} (f : X ⟶ Y) :
    letI := Price.evalRaw ρ
    CanShrink f (evalMatRank ρ f.matrix) := by
  let := Price.evalRaw ρ
  rw [evalMatRank_matrix ρ h]
  exact canShrink (finite_evalRaw ρ h _) _

end Ban
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
