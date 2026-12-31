module

public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.LiftBi
import OAI.NumberTheory.Langlands.LawGenerators
import OAI.NumberTheory.Langlands.Law.ObservePost
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-! Realizability extends from rank-generators. -/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open Law

variable [RankGenerationAPI] [ModelAPI]
  {C D A E : Ac.{0}} [Abel D] [Measured D]
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Abel E] [Measured E]

theorem AF.RankGenerates.realizable_iff {i : AF C D} (hi : i.RankGenerates)
    {F : BiAF D A E} (hF : F.RightScaling) :
    Realizable (observeBi F) ↔ Realizable ((observeBi F).pull i) := by
  refine ⟨fun h => h.pull i, fun h => ?_⟩
  obtain ⟨B, _, _, _, _, _, j, f, hj, -, he⟩ := h.model
  obtain ⟨r, hr⟩ := hF (tUnit A)
  have link ⦃X Y⦄ (p : Mor X Y) :
      (len B).rk (f.map p) = r * (len D).rk (i.map p) := by
    rw [← observe_rk f j, ← he, TLaw.pull_rk, TLaw.rk, observeBi, Test.pair_one]
    exact hr.rk_mul (i.map p)
  obtain ⟨g, hg, ⟨d⟩⟩ := hi.lift f hr.nonneg link
  have hG : ((tensorBi B).pre g j.toAF).RightScaling := by
    intro a
    rw [BiAF.pre_right]
    exact ⟨_, hg.seq (tRight_scales (j a))⟩
  have eq : observeBi F = observe g j.toAF := by
    apply hi.observe_eq hF hG
    exact he.trans (observe_iso d (.refl _)).symm
  rw [eq]
  exact hj.realizable g

end OAI.NumberTheory.Langlands
