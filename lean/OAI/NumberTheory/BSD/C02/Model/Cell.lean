module
public import OAI.NumberTheory.BSD.C02.Model.Tower
import Mathlib.Order.Interval.Set.Union

/-!
# Frequency cells
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Cell

open Filter Topology

variable (p : Nat.Primes) (n : ℕ+)

/-- Cell length. -/
@[expose] def width : ℝ := ((p.val : ℝ) - 1) / n

lemma width_pos : 0 < width p n :=
  div_pos (sub_pos.mpr (by exact_mod_cast p.property.one_lt)) (by positivity)

lemma tendsto_width : Tendsto (width p) divF (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_real

private def cut (i : ℕ) : ℝ := 1 + i * width p n

private lemma cut_zero : cut p n 0 = 1 := by simp [cut]

private lemma cut_n : cut p n n = p.val := by
  rw [cut, width, mul_div_cancel₀ _ (by positivity)]
  ring

private lemma cut_strictMono : StrictMono (cut p n) :=
  fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast h) (width_pos p n)) _

variable {n} (c : Cell n)

private lemma left_eq : c.left p = cut p n c.val := by
  rw [left, cut, width, mul_div_assoc]

private lemma right_eq : c.right p = cut p n (c.val + 1) := by
  rw [right, cut, width, Nat.cast_add, Nat.cast_one, mul_div_assoc]

lemma right_sub_left : c.right p - c.left p = width p n := by
  rw [right_eq, left_eq]
  unfold cut
  push_cast
  ring

lemma one_le_left : 1 ≤ c.left p := by
  rw [left_eq, ← cut_zero p n]
  exact (cut_strictMono p n).monotone (Nat.zero_le _)

lemma left_pos : 0 < c.left p := one_pos.trans_le (c.one_le_left p)

lemma left_lt_right : c.left p < c.right p := by
  rw [← sub_pos, right_sub_left]
  exact width_pos p n

lemma right_le : c.right p ≤ p.val := by
  rw [right_eq, ← cut_n p n]
  exact (cut_strictMono p n).monotone c.isLt

lemma left_mem : c.left p ∈ Set.Ico 1 (p.val : ℝ) :=
  ⟨one_le_left p c, (left_lt_right p c).trans_le (right_le p c)⟩

lemma right_le_left {c c' : Cell n} (h : c < c') : c.right p ≤ c'.left p := by
  rw [right_eq, left_eq]
  exact (cut_strictMono p n).monotone h

lemma wt_pos : 0 < c.wt p :=
  sub_pos.mpr <| by simpa [one_div] using
    one_div_lt_one_div_of_lt (c.left_pos p) (c.left_lt_right p)

lemma wt_le : c.wt p ≤ width p n := by
  have a := c.left_pos p
  have b := a.trans (c.left_lt_right p)
  have e : c.wt p * (c.left p * c.right p) = width p n := by
    rw [wt, ← right_sub_left p c]
    field_simp
  calc
    _ ≤ c.wt p * (c.left p * c.right p) := le_mul_of_one_le_right (wt_pos p c).le
      (one_le_mul_of_one_le_of_one_le (c.one_le_left p)
        ((c.one_le_left p).trans (c.left_lt_right p).le))
    _ = _ := e

lemma Ico_subset :
    Set.Ico (c.left p) (c.right p) ⊆ Set.Ico 1 (p.val : ℝ) :=
  Set.Ico_subset_Ico (c.one_le_left p) (c.right_le p)

variable (n)

lemma pairwise_Ico :
    Pairwise (Function.onFun Disjoint
      (fun c : Cell n => Set.Ico (c.left p) (c.right p))) := by
  intro i j h
  apply Set.Ico_disjoint_Ico.mpr
  rcases h.lt_or_gt with h'|h'
  · exact min_le_of_left_le (le_max_of_le_right (right_le_left p h'))
  · exact min_le_of_right_le (le_max_of_le_left (right_le_left p h'))

lemma iUnion_Ico :
    (⋃ c : Cell n, Set.Ico (c.left p) (c.right p)) = Set.Ico 1 (p.val : ℝ) := by
  refine Set.Subset.antisymm (Set.iUnion_subset (Ico_subset p)) ?_
  simp_rw [left_eq, right_eq]
  have h := Ico_subset_biUnion_Ico n (cut p n)
  rw [cut_zero, cut_n] at h
  refine h.trans (Set.iUnion₂_subset fun i hi => ?_)
  exact Set.subset_iUnion
    (fun c : Cell n => Set.Ico (cut p n c.val) (cut p n (c.val+1)))
    ⟨i, Finset.mem_range.mp hi⟩

lemma sum_diff (f : ℝ → ℝ) :
    ∑ c : Cell n, (f (c.right p) - f (c.left p)) = f p.val - f 1 := by
  simp_rw [right_eq, left_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (cut p n (i+1)) - f (cut p n i)),
    Finset.sum_range_sub (fun i => f (cut p n i)) n, cut_n, cut_zero]

lemma sum_wt :
    ∑ c : Cell n, c.wt p = 1 - (p.val : ℝ)⁻¹ := by
  simpa only [wt, neg_sub_neg, inv_one] using sum_diff p n (fun x => -x⁻¹)

end OAI.NumberTheory.BSD.C02.Cell
