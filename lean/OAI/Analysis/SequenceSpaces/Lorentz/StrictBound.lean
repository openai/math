module

public import OAI.Analysis.SequenceSpaces.Lorentz

/-!
# Strict Lorentz bounds from pointwise inequalities

A bound on the (n+1)-st largest supremum has a finite test. Among any
n+1 indices there must be one for which the bound holds everywhere.
This formulation works before one has proved that the functions are
bounded or that the weighted sequence is summable.
-/

namespace OAI.Analysis.SequenceSpaces.Lorentz

@[expose] public section

open Set
open scoped ENNReal lp

variable {ι X : Type*}

/-- The ℓ²,ʰ size of a family of suprema is below β. The minorization
test on finite sets counts from n = 0, so b 0 controls every value.
Membership in ℓʰ ensures that the norm uses a convergent sum or finite supremum. -/
def HasStrictBound (h : ℝ≥0∞) (F : ι → X → ℝ) (β : ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
    ∃ hb : Memℓp (weighted h b) h,
      ‖(⟨_, hb⟩ : lp (fun _ : ℕ => ℝ) h)‖ < β ∧
      ∀ (n : ℕ) (s : Finset ι), n < s.card → ∃ i ∈ s, ∀ x, F i x ≤ b n

theorem hasStrictBound_iff {h : ℝ≥0∞} (hh : 2 ≤ h) {F : ι → X → ℝ}
    {a : ι → ℝ} (ha : ∀ i, IsLUB (range (F i)) (a i))
    {B β : ℝ} (hs : HasStrongBound a B) :
    HasStrictBound h F β ↔ size h (decreasingRearrangement a) < β := by
  have hp : h ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hh)
  rw [size_eq_norm hp (hs.mem_rank hh)]
  constructor
  · rintro ⟨b, nn, hb, small, test⟩
    apply lt_of_le_of_lt _ small
    apply lp.norm_mono hp
    intro n
    change ‖weighted h (decreasingRearrangement a) n‖ ≤ ‖weighted h b n‖
    rw [norm_weighted (hs.good.rank_nonneg n), norm_weighted (nn n)]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg h n)
    unfold decreasingRearrangement
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro t (rfl | ⟨_, s, hn, high⟩)
    · exact nn n
    obtain ⟨i, hi, upper⟩ := test n s hn
    apply (high i hi).trans
    apply (ha i).2
    rintro _ ⟨x, rfl⟩
    exact upper x
  · intro hlt
    refine ⟨_, hs.good.rank_nonneg, hs.mem_rank hh, hlt, ?_⟩
    intro n s hn
    obtain ⟨i, hi, low⟩ := s.exists_min_image a (Finset.card_pos.mp ((Nat.zero_le n).trans_lt hn))
    have hi' : a i ≤ decreasingRearrangement a n :=
      hs.good.le_rank (Or.inr ⟨hs.nonneg i, s, hn, low⟩)
    exact ⟨i, hi, fun x => ((ha i).1 (mem_range_self x)).trans hi'⟩

end

end OAI.Analysis.SequenceSpaces.Lorentz
