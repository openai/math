module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Subdivision induction for spectral bands -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band

def span (I : Band) := I.hi - I.lo

variable {I J : Band}

theorem span_nonneg (I : Band) : 0 ≤ I.span := sub_nonneg.mpr I.lo_le_hi

theorem span_mono (h : I ≤ J) : I.span ≤ J.span := sub_le_sub h.2 h.1

theorem abs_sub_le_span {r s : ℝ} (hr : r ∈ I.range) (hs : s ∈ I.range) :
    |r - s| ≤ I.span :=
  abs_sub_le_iff.mpr ⟨sub_le_sub hr.2 hs.1, sub_le_sub hs.2 hr.1⟩

/-- A property of subintervals, which can be glued after subdivision,
holds universally if it holds on sufficiently short intervals. -/
theorem induction_small (I : Band) (P : Band → Prop) {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ J ≤ I, J.span ≤ δ → P J)
    (combine : ∀ J ≤ I, ∀ L H, J.Split L H → P L → P H → P J) :
    P I := by
  have aux (n : ℕ) : ∀ J ≤ I, J.span ≤ n * δ → P J := by
    induction n with
    | zero =>
      intro J hJ h
      exact small J hJ (h.trans (by simpa only [Nat.cast_zero, zero_mul] using hδ.le))
    | succ n ih =>
      intro J hJ h
      rcases le_total J.span δ with h'|h'
      · exact small J hJ h'
      unfold span at h h'
      have hm : J.lo + δ ∈ J.range := ⟨by linarith, by linarith⟩
      obtain ⟨L, H, hs, he⟩ := J.split_at hm (add_pos_of_nonneg_of_pos J.lo_nonneg hδ)
      apply combine J hJ L H hs
      · apply small L (hs.left.trans hJ)
        rw [span, hs.lo, he, add_sub_cancel_left]
      · apply ih H (hs.right.trans hJ)
        rw [span, hs.hi, ← hs.mid, he]
        rw [Nat.cast_succ, add_mul, one_mul] at h
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (I.span / δ)
  exact aux n I le_rfl ((div_lt_iff₀ hδ).mp hn).le

private theorem mem_range_add {r : ℝ} (hr : r ∈ (I + J).range) :
    ∃ s ∈ I.range, ∃ t ∈ J.range, s + t = r := by
  obtain ⟨hl, hh⟩ : I.lo + J.lo ≤ r ∧ r ≤ I.hi + J.hi := hr
  rcases le_total r (I.hi + J.lo) with h|h
  · exact ⟨r - J.lo, ⟨by linarith, by linarith⟩, J.lo, J.lo_mem, sub_add_cancel ..⟩
  · exact ⟨I.hi, I.hi_mem, r - I.hi, ⟨by linarith, by linarith⟩, add_sub_cancel ..⟩

theorem mem_range_add_iff {r : ℝ} :
    r ∈ (I + J).range ↔ ∃ s ∈ I.range, ∃ t ∈ J.range, s + t = r := by
  refine ⟨mem_range_add, ?_⟩
  rintro ⟨s, hs, t, ht, rfl⟩
  exact ⟨add_le_add hs.1 ht.1, add_le_add hs.2 ht.2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Band
