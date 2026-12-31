module

public import OAI.NumberTheory.Langlands.FlagSlice
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Cell tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

variable {n : ℕ} {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
variable (C : FlagChain M n)

/-- If the slices of a reference are constant, we can read off its interaction
with a test inside any step of the chain. -/
theorem pair_test {X : Score2 M} {p : Fin n → ℝ}
    (h : ∀ i, X.slice (C.le i) = Score.constant (p i))
    {x k} (lo : C.lo k ≤ x) (hi : x ≤ C.hi k) :
    (Score.ind x).pair X = ∑ i, p i * rk (RankIcc.cut (C.le i) x) := by
  have align : C.Aligned (.ind x) := by
    intro j t
    rw [Score.ge_ind]
    split
    · exact Or.inl le_top
    split
    · rcases le_or_gt j k.castSucc with l|l
      · exact Or.inl ((C.mono l).trans lo)
      · exact Or.inr (hi.trans (C.mono l))
    · exact Or.inr bot_le
  refine (C.pair_sum_slice (.ind x) X align).trans ?_
  simp [h, mul_comm]

theorem charge_call {p : Fin n → ℝ} (hp : Antitone p) {x k}
    (lo : C.lo k ≤ x) (hi : x ≤ C.hi k) :
    (∑ i, p i * rk (RankIcc.cut (C.le i) x)) - p k * rk x =
      ∑ i, max (p i - p k) 0 * C.mass i := by
  rw [← C.sum_rk_cut x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  rcases lt_trichotomy i k with e|rfl|e
  · have r := (C.hi_le_lo e).trans lo
    rw [max_eq_left (sub_nonneg.mpr (hp e.le)), C.rk_cut_cell, inf_eq_right.mpr r,
      inf_eq_right.mpr ((C.le i).trans r)]; rfl
  · simp
  · have r := hi.trans (C.hi_le_lo e)
    rw [max_eq_right (sub_nonpos.mpr (hp e.le)), C.rk_cut_cell, inf_eq_left.mpr (r.trans (C.le i)),
      inf_eq_left.mpr r]
    ring

end OAI.NumberTheory.Langlands.BlochKato.Warp
