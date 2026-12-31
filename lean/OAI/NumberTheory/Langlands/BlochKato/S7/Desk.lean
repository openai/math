module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Optimizer
import OAI.NumberTheory.Langlands.BlochKato.S7.Wage
import OAI.NumberTheory.Langlands.FuelAlgebra
import OAI.NumberTheory.Langlands.Score2.IndicatorDense

/-!
# Cut readiness for optimizer theorem, and score interpolation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set _root_.Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Desk

abbrev pair (S : Desk L) := (S.ax false).pairWith (S.ax true)

structure Ready (S : Desk L) : Prop where
  apos : 0 < S.a
  bpos : 0 < S.b
  raw_axis (i) : GoodRaw S.ok (S.fee i)
  l2_axis (i) : (S.ax i).hn.L2
  ok_dense (x : L) (ε : ℝ) (he : 0 < ε) : ∃ y, S.ok y ∧ rdist x y < ε
  neat_ok {x} (hx : S.neat x) : S.ok x
  neat_mix (x) : (S.D none).Regular x ↔ S.neat x
  under_axis (i) {x} (hx : S.ok x) : (S.fee i x : EReal) ≤ S.ax i x
  exact_axis (i) {x} (hx : S.neat x) : S.ax i x = ↑(S.fee i x)
  reserve : ∃ c, S.pair.HasReserve c

namespace Ready

variable {S : Desk L} (h : S.Ready)
include h

theorem raw : ∀ i, GoodRaw S.ok (S.d i)
  | none => ((h.raw_axis false).mul S.a.coe_nonneg).add
      ((h.raw_axis true).mul S.b.coe_nonneg)
  | some i => h.raw_axis i

theorem under (i) {x} (hx : S.ok x) : (S.d i x : EReal) ≤ S.D i x := by
  cases i
  · simp only [D,d,EReal.coe_add, EReal.coe_mul, Degree.add_apply, Degree.smul_apply]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h.under_axis _ hx) (by positivity))
      (mul_le_mul_of_nonneg_left (h.under_axis _ hx) (by positivity))
  · exact h.under_axis _ hx

theorem accurate (i) {x} (hx : S.neat x) : S.D i x = ↑(S.d i x) := by
  cases i
  · simp [D,d,h.exact_axis _ hx]
  · exact h.exact_axis _ hx

theorem valid (i) {x} (hx : S.ok x) : S.D i x ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (h.under i hx)).ne'

variable [Degree.GridAPI.{0}]

theorem l2 : ∀ i, (S.D i).hn.L2
  | none =>
    let a := ((S.ax false).pf (h.l2_axis _)).smul_l2 S.a
    let b := ((S.ax true).pf (h.l2_axis _)).smul_l2 S.b
    ((S.a • S.ax false).pf a).add_l2 b
  | some i => h.l2_axis i

theorem pf (i) : (S.D i).PotentialFacts := (S.D i).pf (h.l2 i)

theorem mix : (S.pair.mix S.a S.b).Same S.φ :=
  (h.pf false).pair_mix (h.l2 true) h.apos h.bpos

theorem dom : S.φ.dom = S.pair.dom :=
  h.mix.1.symm.trans (DegreePair.mix_dom ..)

open scoped RankMetric in
theorem dense : Dense S.φ.dom := by
  let := Ranked.metricSpace L
  apply Score2.dense_of_ind_dense S.φ.concave.1
  · exact fun _ hx _ ht => ((h.pf _).dilate_mem _ ht).mpr hx
  · intro a
    have eq : (0 : Score2 L).addConst a = .constant a :=
      Score2.toScore_injective (by simp [Score.addConst_eq_add])
    rw [← eq]
    exact ((h.pf _).addConst_mem _ a).mpr (Degree.zero_mem_dom _)
  · intro x
    refine Metric.mem_closure_iff.mpr fun ε he => ?_
    obtain ⟨y,hy,hd⟩ := h.ok_dense x ε he
    exact ⟨y,((h.pf _).ind_mem y).mpr (h.valid _ hy),hd⟩

variable [Degree.EnergyAPI.{0}]

theorem neat_bot : S.neat ⊥ :=
  (h.neat_mix _).mp ((S.D none).ef.regular_bot.mpr (h.l2 none))

theorem neat_top : S.neat ⊤ :=
  (h.neat_mix _).mp ((S.D none).ef.regular_top.mpr (h.l2 none))

theorem upper (i) {X} (hx : Test S.ok X) :
    X ∈ (S.val i).dom ∧ wage (S.d i) X ≤ S.val i X := by
  have le := hx.wage_le (S.D i) (h.accurate i h.neat_bot)
    (h.accurate i h.neat_top) (fun _ => h.under i)
  have mem := ((h.pf i).mem_dom _).mpr ((EReal.bot_lt_coe _).trans_le le).ne'
  rw [(h.pf i).lovasz_eq mem] at le
  exact ⟨mem,EReal.coe_le_coe_iff.mp le⟩

theorem pixel (i) {X} (hx : Test S.neat X) : wage (S.d i) X = S.val i X := by
  have mem := (h.upper i ⟨hx.step,fun t => h.neat_ok (hx.cuts t)⟩).1
  apply EReal.coe_eq_coe_iff.mp
  rw [← hx.lovasz _ (fun _ => h.accurate i)]
  exact (h.pf _).lovasz_eq mem

end Ready
end Desk

end OAI.NumberTheory.Langlands.BlochKato.S7
