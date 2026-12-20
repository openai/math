module

public import OAI.NumberTheory.BSD.C04.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Box

def gridBound (B : Box) (C : ℝ) (n : ℕ) {α : Type} [Fintype α] (a : α → ℝ) : ℝ :=
  C * B.band.lower * Real.log n * (B.h / B.band.ell + ∑ i, a i / n^2)

variable (B : Box) {C K : ℝ} {n : ℕ} {α : Type} [Fintype α] {a : α → ℝ}

lemma gridBound_mono (h : C ≤ K) (ha : ∀ i, 0 ≤ a i) :
    B.gridBound C n a ≤ B.gridBound K n a := by
  have : 0 ≤ Real.log n := by
    cases n
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h B.band.lower_pos.le) this)
    (add_nonneg (div_nonneg B.pos.le B.band.ell_pos.le)
      (Finset.sum_nonneg fun i _ => div_nonneg (ha i) (sq_nonneg _)))

lemma gridBound_nonneg (h : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ B.gridBound C n a := by
  simpa [gridBound] using B.gridBound_mono (n := n) h ha

end OAI.NumberTheory.BSD.Box
