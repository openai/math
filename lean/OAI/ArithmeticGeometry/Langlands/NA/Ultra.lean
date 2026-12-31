module

public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Nonarchimedean triangle inequality helpers
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.NA

variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {x y z : E} {r : ℝ}

lemma add_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma add_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

lemma sub_le (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_le hx (by simpa)

lemma sub_lt (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx (by simpa)

lemma sub_trans_le (hx : ‖x - y‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  simpa using add_le hx hy

lemma sub_trans_lt (hx : ‖x - y‖ < r) (hy : ‖y - z‖ < r) : ‖x - z‖ < r := by
  simpa using add_lt hx hy

lemma add_eq_right (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]

lemma add_eq_left (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by rw [add_comm, add_eq_right h]

lemma norm_eq (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa using add_eq_right h

variable {ι : Type*} {s : Finset ι} {f : ι → E}

lemma sum_le (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h

lemma sum_lt (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  obtain ⟨i, hi, hi'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
  exact hi'.trans_lt (h i hi)

lemma sum_sub_single_lt (hr : 0 < r) {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < r) : ‖(∑ j ∈ s, f j) - f i‖ < r := by
  classical
  rw [← s.sum_erase_add _ hi, add_sub_cancel_right]
  exact sum_lt hr (fun j hj => h _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)

end OAI.ArithmeticGeometry.Langlands.NA
