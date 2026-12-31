module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An interval branching rule. Samples in the interiors select a unique child;
boundary points may follow either neighbor (harmless for probability,
and convenient for compact-set arguments). -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
@[expose] public section
noncomputable section

structure Branch (α : Type) where
  size : ℕ
  cut : ℕ → ℝ
  first : cut 0 = 0
  last : cut size = 1
  gap : ∀ i < size, cut i < cut (i+1)
  child : ℕ → α

namespace Branch

open Finset Set
variable {α : Type} (b : Branch α)

def width (i : ℕ) : ℝ := b.cut (i+1) - b.cut i

def into (i : ℕ) (x : ℝ) : ℝ := b.cut i + b.width i * x

/-- Weighted mean, weights indexed in `[0,size)`. -/
def avg (f : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range b.size, b.width i * f i

lemma size_pos : 0 < b.size := Nat.pos_of_ne_zero fun h =>
  zero_ne_one (b.first.symm.trans (h ▸ b.last))

lemma width_pos {i : ℕ} (hi : i < b.size) : 0 < b.width i :=
  sub_pos.mpr (b.gap _ hi)

lemma sum_width : ∑ i ∈ Finset.range b.size, b.width i = 1 := by
  unfold width
  rw [sum_range_sub, b.last, b.first, sub_zero]

lemma cut_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ b.size) : b.cut i ≤ b.cut j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (b.gap _ hj).le

lemma cut_nonneg {i : ℕ} (hi : i ≤ b.size) : 0 ≤ b.cut i :=
  b.first ▸ b.cut_mono i.zero_le hi

lemma cut_le {i : ℕ} (hi : i ≤ b.size) : b.cut i ≤ 1 :=
  b.last ▸ b.cut_mono hi le_rfl

lemma into_zero (i : ℕ) : b.into i 0 = b.cut i := by rw [into, mul_zero, add_zero]
lemma into_one (i : ℕ) : b.into i 1 = b.cut (i+1) := by rw [into, mul_one, width, add_sub_cancel]
lemma into_strict {i : ℕ} (hi : i < b.size) : StrictMono (b.into i) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (b.width_pos hi)) _

lemma into_mem_iff {i : ℕ} (hi : i < b.size) {x : ℝ} :
    b.into i x ∈ Icc (b.cut i) (b.cut (i+1)) ↔ x ∈ Icc 0 1 := by
  rw [← b.into_zero i, ← b.into_one, mem_Icc, mem_Icc,
    (b.into_strict hi).le_iff_le, (b.into_strict hi).le_iff_le]

lemma into_mem {i : ℕ} (hi : i < b.size) {x : ℝ} (hx : x ∈ Icc 0 1) :
    b.into i x ∈ Icc 0 1 :=
  Icc_subset_Icc (b.cut_nonneg hi.le) (b.cut_le hi) ((b.into_mem_iff hi).mpr hx)

lemma exists_into {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i < b.size, ∃ y ∈ Icc 0 1, b.into i y = x := by
  have end_le : x ≤ b.cut (b.size - 1 + 1) := by
    rw [Nat.sub_add_cancel b.size_pos, b.last]
    exact hx.2
  have ex : ∃ i, x ≤ b.cut (i+1) := ⟨_, end_le⟩
  let i := Nat.find ex
  have hi : i < b.size :=
    (Nat.find_min' ex end_le).trans_lt (Nat.sub_lt b.size_pos Nat.one_pos)
  have h : b.cut i ≤ x := by
    cases e : i with
    | zero => exact b.first.symm ▸ hx.1
    | succ j => exact le_of_not_ge (Nat.find_min ex (show j < i by omega))
  let y := (x - b.cut i) / b.width i
  have eq : b.into i y = x := by
    unfold y
    rw [into, mul_div_cancel₀ _ (b.width_pos hi).ne', add_sub_cancel]
  refine ⟨i, hi, y, (b.into_mem_iff hi).mp ?_, eq⟩
  rw [eq]
  exact ⟨h, Nat.find_spec ex⟩

lemma avg_congr {f g : ℕ → ℝ} (h : ∀ i < b.size, f i = g i) :
    b.avg f = b.avg g :=
  sum_congr rfl fun i hi => congrArg _ (h i (mem_range.mp hi))

lemma avg_const (c : ℝ) : b.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, b.sum_width, one_mul]

lemma avg_add (f g : ℕ → ℝ) :
    b.avg (fun i => f i + g i) = b.avg f + b.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub (f g : ℕ → ℝ) :
    b.avg (fun i => f i - g i) = b.avg f - b.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (f : ℕ → ℝ) (c : ℝ) : b.avg (fun i => f i * c) = b.avg f * c := by
  simp only [avg, ← mul_assoc, ← sum_mul]

lemma avg_mono {f g : ℕ → ℝ} (h : ∀ i < b.size, f i ≤ g i) :
    b.avg f ≤ b.avg g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi))
    (b.width_pos (mem_range.mp hi)).le

lemma avg_le {f : ℕ → ℝ} {c : ℝ} (h : ∀ i < b.size, f i ≤ c) : b.avg f ≤ c :=
  le_trans (b.avg_mono (g := fun _ => c) h) (b.avg_const _).le

lemma le_avg {f : ℕ → ℝ} {c : ℝ} (h : ∀ i < b.size, c ≤ f i) : c ≤ b.avg f :=
  le_trans (b.avg_const _).ge (b.avg_mono h)

end Branch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat
