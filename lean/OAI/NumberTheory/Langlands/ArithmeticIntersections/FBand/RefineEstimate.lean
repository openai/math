module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import Mathlib.Tactic.Linarith

/-!
# Estimates on subbands

`FBand.nonpos_of_refine` avoids general Riemann sums in the row proofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand

variable {L : ℝ} {I J : FBand L}

lemma lower_anti (h : I ≤ J) : J.lower ≤ I.lower := Real.exp_le_exp.mpr h.1
lemma upper_mono (h : I ≤ J) : I.upper ≤ J.upper := Real.exp_le_exp.mpr h.2

lemma moment_mono (h : I ≤ J) : I.moment ≤ J.moment :=
  sub_le_sub (upper_mono h) (lower_anti h)

variable (I)

lemma exp_len_mul_lower : Real.exp I.len * I.lower = I.upper := by
  unfold lower len upper
  rw [← Real.exp_add, sub_add_cancel]

lemma lower_estimate : I.len * I.lower ≤ I.moment := by
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp I.len) I.lower_pos.le
  rw [exp_len_mul_lower] at this
  unfold moment; linarith

lemma upper_estimate : I.moment ≤ I.len * I.upper := by
  have heq : Real.exp (-I.len) * I.upper = I.lower := by
    unfold lower len upper
    rw [← Real.exp_add, neg_sub, sub_add_cancel]
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-I.len)) I.upper_pos.le
  rw [heq] at this
  unfold moment; linarith

lemma moment_sub_le :
    I.moment - I.len * I.lower ≤ I.len * I.moment := by
  nth_rw 2 [moment]
  rw [mul_sub]
  exact sub_le_sub I.upper_estimate le_rfl

/-- A quantity estimated on arbitrary refinements, with an error bounded by
band length × frequency variation, is nonpositive. -/
lemma nonpos_of_refine {x : ℝ} (C : ℝ)
    (h : ∀ s : Finset (FBand L), Partition s I.lo I.hi →
      x ≤ ∑ J ∈ s, C * (J.len * J.moment)) : x ≤ 0 := by
  by_contra! hx
  have hc : 0 < C := by
    have hp := hx.trans_le (h _ (.singleton I))
    simpa [mul_pos_iff_of_pos_right (mul_pos I.len_pos I.moment_pos)] using hp
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos hx (mul_pos hc I.moment_pos))
  rw [lt_div_iff₀ (mul_pos hc I.moment_pos), mul_left_comm] at hδ'
  obtain ⟨s,p,H⟩ := exists_partition_small I.lt.le (I.len_pos.trans_le I.len_le) hδ
  refine hδ'.not_ge ((h s p).trans ?_)
  have eqm : ∑ J ∈ s, J.moment = I.moment := p.sum_moment
  rw [← eqm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun J hJ ↦ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (H J hJ) J.moment_pos.le) hc.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand
