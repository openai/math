module

public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Matrix bounds over ultrametric fields

Matrices with unit-norm diagonal and smaller off-diagonal entries preserve
the supremum norm. The entry conditions are stable under tensor powers.
-/

namespace OAI.Analysis

open IsUltrametricDist

variable {J K : Type*} [NormedField K]

/-- The diagonal entries have norm one and the off-diagonal entries have norm less than one. -/
public structure IsNearDiagonal (M : J → J → K) : Prop where
  diag j : ‖M j j‖ = 1
  off {j k} : j ≠ k → ‖M j k‖ < 1

namespace IsNearDiagonal

variable {M : J → J → K}

public lemma norm_entry_le_one (h : IsNearDiagonal M) (j k : J) : ‖M j k‖ ≤ 1 := by
  rcases eq_or_ne j k with rfl|ne
  · exact (h.diag _).le
  exact (h.off ne).le

public lemma tensorPower {I : Type*} [Fintype I] (h : IsNearDiagonal M) :
    IsNearDiagonal (fun j k : I → J => ∏ i, M (j i) (k i)) where
  diag j := by simp [norm_prod, h.diag]
  off {j k} ne := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [norm_prod]
    refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ {i})
      (fun _ _ => norm_nonneg _) (fun _ _ _ => h.norm_entry_le_one _ _)).trans_lt ?_
    rw [Finset.prod_singleton]
    exact h.off hi

open Finset in
public lemma norm_coeff_le_one [Fintype J] [IsUltrametricDist K] (h : IsNearDiagonal M) {c : J → K}
    (hb : ∀ j, ‖∑ k, c k * M j k‖ ≤ 1) (j₀ : J) : ‖c j₀‖ ≤ 1 := by
  classical
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => ‖c j‖)
  refine (hj j₀).trans ?_
  by_contra hnle
  have big := lt_of_not_ge hnle
  replace hb := (hb j).trans_lt big
  let d k := c k * M j k
  have di : ‖d j‖ = ‖c j‖ := by simp [d, h.diag]
  change ‖∑ k, d k‖ < ‖c j‖ at hb
  rw [← add_sum_erase _ _ (mem_univ j)] at hb
  have sm : ‖∑ k ∈ univ.erase j, d k‖ < ‖d j‖ := by
    rw [di]
    rcases (univ.erase j).eq_empty_or_nonempty with he|hn
    · simpa [he] using zero_lt_one.trans big
    obtain ⟨k,hk,b⟩ := exists_norm_finsetSum_le_of_nonempty hn d
    refine b.trans_lt ?_
    simp only [d, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hj k) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (zero_lt_one.trans big) (h.off (mem_erase.mp hk).1.symm))
  rw [norm_add_eq_max_of_norm_ne_norm sm.ne', max_eq_left sm.le, di] at hb
  exact lt_irrefl _ hb

end IsNearDiagonal

end OAI.Analysis
