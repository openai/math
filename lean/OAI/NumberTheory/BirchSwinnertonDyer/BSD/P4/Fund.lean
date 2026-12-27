module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pay

/-!
Allocating a hub budget among the leaves, pointwise in a dart family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 BSD.Bound

private lemma part_sum_le (s t : Finset ℝ) (f : ℝ → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ t, if i ∈ s then f i else 0) ≤ ∑ i ∈ s, f i := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ m => (Finset.mem_filter.mp m).2) (fun _ m _ => h _ m)

namespace Ribbon

variable (X : Ribbon)

def halfCash (i : ℝ) : ℝ :=
  if i ∈ X.leaves then (X.star.spoke i).cash X.scale (X.width i) / 2 else 0

lemma halfCash_nonneg (i) : 0 ≤ X.halfCash i :=
  ite_nonneg (by exact div_nonneg (Spoke.cash_nonneg ..) (by norm_num)) le_rfl

lemma core_le_halfCash {i} (h : i ∈ X.leaves) :
    (X.star.spoke i).core X.scale (X.width i) / 2 ≤ X.halfCash i := by
  rw [halfCash, ite_eq_left h]
  exact div_le_div_of_nonneg_right (Spoke.core_le_cash ..) (by norm_num)

lemma sum_halfCash_le (t : Finset ℝ) :
    (∑ i ∈ t, X.halfCash i) ≤ X.buffer / 2 := by
  rw [buffer, Finset.sum_div]
  exact part_sum_le _ _ _ (fun _ _ => div_nonneg (Spoke.cash_nonneg ..) (by norm_num))

end Ribbon

namespace Dart

variable (d : Dart)

def reserve : ℝ := max d.X.buffer d.Y.buffer + d.surcharge

def share (i : ℝ) : ℝ :=
  d.X.halfCash i + d.Y.halfCash i +
    if i ∈ d.extra then (d.Y.star.spoke i).bonus (d.Y.width i) else 0

lemma le_share (i) : d.X.halfCash i + d.Y.halfCash i ≤ d.share i :=
  le_add_of_nonneg_right (ite_nonneg (Spoke.bonus_nonneg ..) le_rfl)

lemma share_nonneg (i) : 0 ≤ d.share i :=
  (add_nonneg (d.X.halfCash_nonneg i) (d.Y.halfCash_nonneg i)).trans (d.le_share i)

lemma sum_share_le (t : Finset ℝ) : (∑ i ∈ t, d.share i) ≤ d.reserve := by
  rw [reserve]
  unfold share
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine add_le_add ((add_le_add (d.X.sum_halfCash_le t) (d.Y.sum_halfCash_le t)).trans ?_)
    (part_sum_le _ _ _ (fun _ _ => Spoke.bonus_nonneg ..))
  linarith only [le_max_left d.X.buffer d.Y.buffer,le_max_right d.X.buffer d.Y.buffer]

lemma share_le (i) : d.share i ≤ d.reserve := by simpa using d.sum_share_le {i}

lemma core_le_share {i} (m : i ∈ d.X.leaves) :
    (d.X.star.spoke i).core d.X.scale (d.X.width i) / 2 ≤ d.share i :=
  (d.X.core_le_halfCash m).trans
    ((le_add_of_nonneg_right (d.Y.halfCash_nonneg i)).trans (d.le_share i))

variable {d} {C : Context}

lemma Valid.offset_le_share (h : d.Valid C) {i} (m : i ∈ d.X.leaves)
    (n : (d.offset i).seam ≠ 0) :
    (d.X.star.spoke i).core d.X.scale (d.X.width i) / 2 +
      (mass (rev (d.offset i).seam) + (-(d.offset i).seam).credit d.X.scale) ≤ d.share i := by
  have k : i ∈ d.keys := by
    by_contra a; simp [d.offset_notMem a] at n
  refine (add_le_add (d.X.core_le_halfCash m)
    (le_trans ?_ (d.Y.core_le_halfCash (h.keys k)))).trans (d.le_share i)
  rw [d.offset_mem k,h.trim.scale]
  exact WX.fee_le_half_core ..

lemma Valid.extra_le_share (h : d.Valid C) {i} (m : i ∈ d.extra) :
    mass (rev (d.offset i).seam) +
      (-(d.offset i).seam).credit (d.X.width i - mass (d.offset i).seam) ≤ d.share i := by
  rw [share, ite_eq_left m, d.offset_mem (h.extra m), h.trim.width]
  exact add_le_add
    (((WX.mass_le_half_core ..).trans (d.Y.core_le_halfCash (h.keys (h.extra m)))).trans
      (le_add_of_nonneg_left (d.X.halfCash_nonneg _))) le_rfl

lemma Valid.ceil_eq (h : d.Valid C) :
    (d.data C).ceil = d.X.margin C + d.reserve - d.X.width d.X.star.root := by
  change max (d.X.ceil C) (d.Y.ceil C) + _ = _
  unfold Ribbon.ceil Ribbon.margin
  rw [h.trim.width,h.trim.root,h.trim.coeff, reserve,
    max_sub_sub_right,max_add_add_left]
  abel

lemma Valid.floor_eq (h : d.Valid C) :
    (d.data C).floor = -(d.X.margin C + d.reserve) - d.X.width d.X.star.root := by
  change min (d.X.floor C) (d.Y.floor C) - _ = _
  unfold Ribbon.floor Ribbon.margin
  rw [h.trim.width,h.trim.root,h.trim.coeff, reserve,
    min_sub_sub_right,min_neg_neg,max_add_add_left]
  abel

variable {α : Type} {u : α → ℝ} {D : α → Dart}

lemma Ctrl.reserve (h : Ctrl C u D) : ExpLin u (fun i => (D i).reserve) :=
  (h.X.buffer.max h.Y.buffer).add h.surcharge

lemma Ctrl.share (h : Ctrl C u D) (x : α → ℝ) : ExpLin u (fun i => (D i).share (x i)) :=
  h.reserve.of_le' fun i => by
    simpa [abs_of_nonneg ((D i).share_nonneg _)] using (D i).share_le (x i)

end Dart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
