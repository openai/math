module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Ordinary profits in arithmetic limits
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  [∀ i, Coherent (R i)] [Coherent S]

theorem UI.of_profit {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)
    (hr : Tendsto (fun i => (A i).rank) U.f (𝓝 (rk (⊤ : L))))
    (hd : Tendsto (fun i => (A i).deg) U.f (𝓝 D.total))
    (hp : ∀ t, Tendsto (fun i => (A i).degree.profit t) U.f (𝓝 (D.profit t))) :
    UI U A := by
  refine ui_iff_deviation.mpr ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨c, hc⟩ := exists_gt (rk (⊤ : L))
    exact ⟨c, hr.eventually (ge_mem_nhds hc)⟩
  · obtain ⟨t, ht⟩ := (D.tendsto_profit_atTop.eventually (gt_mem_nhds hε)).exists
    simp only [Bundle.dPlus_eq_profit]
    exact ⟨t, (hp t).eventually (ge_mem_nhds ht)⟩
  · obtain ⟨t, ht⟩ := (D.tendsto_profit_atBot.eventually
      (gt_mem_nhds (lt_add_of_pos_right D.total hε))).exists
    have le : D.profit t - (D.total - t * rk (⊤ : L)) < ε := by linarith
    simp only [Bundle.dNeg, Bundle.dPlus_eq_profit]
    exact ⟨t, ((hp t).sub (hd.sub (hr.const_mul t))).eventually (ge_mem_nhds le)⟩

theorem UI.of_dAbs (hr : ∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c)
    (h : Tendsto (fun i => (A i).dAbs 0) U.f (𝓝 0)) :
    UI U A := by
  refine UI.of_escape hr fun ε hε => ⟨0, ?_⟩
  simpa only [Bundle.dAbs, Bundle.escape, neg_zero] using h.eventually (ge_mem_nhds hε)

namespace Bridge

variable {p : Passage U R S} (b : Bridge p A B)
  {t : I → ℝ} {x : ℝ} (ht : Tendsto t U.f (𝓝 x))

include b ht

theorem tendsto_dPlus :
    Tendsto (fun i => (A i).dPlus (t i)) U.f (𝓝 (B.dPlus x)) := by
  apply EReal.tendsto_coe.mp
  simpa only [Bundle.tiltSup_nil] using b.tendsto_tiltSup_nil ht

theorem tendsto_profit :
    Tendsto (fun i => (A i).degree.profit (t i)) U.f (𝓝 (B.degree.profit x)) := by
  simpa only [Bundle.dPlus_eq_profit] using b.tendsto_dPlus ht

theorem tendsto_dNeg :
    Tendsto (fun i => (A i).dNeg (t i)) U.f (𝓝 (B.dNeg x)) :=
  (b.tendsto_dPlus ht).sub (b.tendsto_deg.sub (ht.mul b.tendsto_rank))

theorem tendsto_dAbs :
    Tendsto (fun i => (A i).dAbs (t i)) U.f (𝓝 (B.dAbs x)) :=
  (b.tendsto_dPlus ht).add (b.tendsto_dNeg ht)

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
