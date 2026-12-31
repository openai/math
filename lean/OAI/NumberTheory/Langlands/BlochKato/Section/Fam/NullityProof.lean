module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityStatement
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Nullity.Scope

/-!
# Nullity assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Nullity Filter Topology

variable [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  {D : DivSys} {F : Fam D} [F.Sound]

private lemma approximates {M : F.Model} {i} (hm : M.Clean i) {x} (h : F.Thin i x) :
    ∃ a : ℕ → F.Generic, (∀ n, F.Thin i (a n) ∧ F.Regular (a n)) ∧
      Tendsto a atTop (𝓝 x) ∧ Tendsto (fun n => M.axis i (a n)) atTop (𝓝 (M.axis i x)) := by
  let f := M.axis i
  choose a thin reg opt using fun n : ℕ => bid_won hm le_rfl h h 0 (Nat.cast_nonneg n)
  have low (n : ℕ) z : f z - ↑(n * dist x z) ≤ f (a n) - ↑(n * dist x (a n)) := by
    simpa only [bid, Degree.net, zero_mul, EReal.coe_zero, sub_zero, dist_eq_rdist,
      rdist] using opt n z
  have t : Tendsto a atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨z, hz, near⟩ := Metric.mem_closure_iff.mp (F.rr.dense_regular x) ε he
    have e : f z = _ := (f.coe_of_ne_bot (F.rr.axis_regular M i hz).finite).symm
    obtain ⟨C,b⟩ := f.bounded
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((C-(f z).toReal)/(ε - dist x z)))] with n hn
    have r := (low n z).trans (EReal.sub_le_sub (b _) le_rfl)
    rw [e, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at r
    rw [dist_comm]
    by_contra! far
    linarith [mul_le_mul_of_nonneg_left far (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      (div_lt_iff₀ (sub_pos.mpr near)).mp hn]
  refine ⟨a, fun n => ⟨thin n,reg n⟩, t, tendsto_order.2 ⟨fun _ l => .of_forall fun n =>
      l.trans_le ?_, fun u l => t.eventually (f.upperSemicontinuous x u l)⟩⟩
  have r := low n x
  rw [dist_self, mul_zero, EReal.coe_zero, sub_zero] at r
  refine r.trans ?_
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact add_le_of_nonpos_right (EReal.coe_nonpos.mpr (neg_nonpos.mpr (by positivity)))

variable (F)

theorem nullityFacts : F.NullityFacts where
  free_clean := free_clean F
  closed_thin _ := closed
  thin_sup hx hy := (thin_pair hx hy).1
  thin_inf hx hy := (thin_pair hx hy).2
  thin_sSup := thin_sup
  thin_sInf := thin_inf
  prox := prox
  approximates := approximates
  slice_hn hm _ _ h := slice_hn hm h
  kernel hm _ _ := kernel hm

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
