module
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.WindowSum

/-!
# Gaps of sums. Rank additivity defects.

* Gap from `x` to `y` subadditive on joins (in `x`) or meets (in `y`).
* `redundancy` = defect in rank additivity on a finite family. Monotone in the
  indexing finset; monotone in the family members.
* `Nominal s x w e` for almost direct family `x` of approximate ranks `w`,
  both claims within summed error budget `e`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {L α : Type*}

namespace Val
variable [Lattice L] (v : Val L)

lemma gap_add_source (x y z : L) : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  simpa only [sup_idem] using v.gap_sup_le x y z z

lemma gap_add_target (x y z : L) : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  simpa only [inf_idem] using v.gap_inf_le x x y z

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    v.gap (s.sup x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    v.gap (ws s x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le hz]
  | insert i s h ih =>
    rw [ws_insert h, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

end Val

section
variable [ValLat L]

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z :=
  (lenVal L).gap_add_source ..

lemma gap_add_target (x y z : L) : gap x (y ⊓ z) ≤ gap x y + gap x z :=
  (lenVal L).gap_add_target ..

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_sup_sum ..

lemma gap_ws_sum [Zero L] (s : Finset α) (x : α → L) {z : L} (hz : 0 ≤ z) :
    gap (ws s x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_ws_sum s x hz

end

variable [RankLat L]

lemma gap_le_len (x y : L) : gap x y ≤ len x :=
  sub_le_self _ (len_nonneg _)

lemma len_add_sup (x y : L) : len (x ⊔ y) ≤ len x + len y := by
  rw [← len_val]
  exact le_add_of_nonneg_left (len_nonneg _)

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  simpa [gap_eq] using gap_sup_sum s x ⊥

/-- Directness defect. -/
def redundancy (s : Finset α) (x : α → L) :=
  (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

lemma len_sum_eq (s : Finset α) (x : α → L) :
    len (s.sup x) = (∑ i ∈ s, len (x i)) - redundancy s x :=
  (sub_sub_cancel _ _).symm

variable {s t : Finset α} {x y : α → L}

lemma redundancy_union [DecidableEq α] (h : Disjoint s t) (x : α → L) :
    redundancy (s ∪ t) x = redundancy s x + redundancy t x + len (s.sup x ⊓ t.sup x) := by
  unfold redundancy
  rw [Finset.sum_union h, Finset.sup_union]
  linarith [len_val (s.sup x) (t.sup x)]

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

lemma redundancy_subset (h : s ⊆ t) (x : α → L) :
    redundancy s x ≤ redundancy t x := by
  classical
  rw [← Finset.union_sdiff_of_subset h, redundancy_union Finset.disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (redundancy_nonneg ..)) (len_nonneg _)

lemma redundancy_mono (h : ∀ i ∈ s, x i ≤ y i) : redundancy s x ≤ redundancy s y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [redundancy_insert hi, redundancy_insert hi]
    exact add_le_add (ih h.2)
      (len_mono (inf_le_inf h.1 (Finset.sup_mono_fun h.2)))

/-- Nominal masses of almost-direct cells. -/
def Nominal (s : Finset α) (x : α → L) (w : α → ℝ) (e : ℝ) : Prop :=
  (∑ i ∈ s, |len (x i) - w i|) + redundancy s x ≤ e

namespace Nominal

variable {w : α → ℝ} {e : ℝ} (h : Nominal s x w e)
include h

lemma mono {e' : ℝ} (he : e ≤ e') : Nominal s x w e' := le_trans h he

lemma error : (∑ i ∈ s, |len (x i) - w i|) ≤ e :=
  le_trans (le_add_of_nonneg_right (redundancy_nonneg ..)) h

lemma direct : redundancy s x ≤ e := by
  unfold Nominal at h
  refine le_trans (le_add_of_nonneg_left ?_) h
  exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

lemma subset (ht : t ⊆ s) : Nominal t x w e :=
  le_trans (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _))
    (redundancy_subset ht x)) h

lemma sum_len : |(∑ i ∈ s, len (x i)) - ∑ i ∈ s, w i| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  exact le_trans (Finset.abs_sum_le_sum_abs ..) h.error

lemma span : |len (s.sup x) - ∑ i ∈ s, w i| ≤ e := by
  rw [len_sum_eq, sub_right_comm, ← Finset.sum_sub_distrib]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_of_nonneg (redundancy_nonneg ..)]
  exact le_trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl) h

end Nominal

lemma Nominal.inf_univ [Fintype α] {w : α → ℝ} {e : ℝ} (h : Nominal Finset.univ x w e)
    (hd : Disjoint s t) :
    len (s.sup x ⊓ t.sup x) ≤ e := by
  classical
  have g := (h.subset (Finset.subset_univ (s ∪ t))).direct
  rw [redundancy_union hd] at g
  exact le_trans (le_add_of_nonneg_left
    (add_nonneg (redundancy_nonneg ..) (redundancy_nonneg ..))) g

end OAI.NumberTheory.HeckeWeil.AR
