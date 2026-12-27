module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dart

/-!
# Order and exact-sequence geometry for darts

A monotone pair gives an arrow of interval stars: multiplying by the shift
kills each defining equation. For a line, these become adjacent intervals
at one leaf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace Dart

/-- Leaf intervals move down. -/
structure Rel (d e : Dart) : Prop where
  root : d.X.star.root = e.X.star.root
  coeff : d.X.coeff = e.X.coeff
  base : d.X.base = e.X.base
  leaves : d.X.leaves ⊆ e.X.leaves
  spoke : ∀ i ∈ d.X.leaves, e.X.star.spoke i ≤ d.X.star.spoke i
  offset : ∀ i, e.offset i ≤ d.offset i

/-- Splitting a leaf interval. -/
structure Line (i : ℝ) (d e f : Dart) : Prop where
  big : d.X = e.X
  trim : e.X.Trim f.X {i}
  left : d.offset i = f.X.star.spoke i
  off : ∀ j, j ≠ i → d.offset j = e.offset j
  none : e.offset i = 0
  right : e.offset = f.offset

variable {C : Context} {i : ℝ} {d e f : Dart}

lemma Line.rel₁ (h : Line i d e f) : d.Rel e := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [h.big]
  · rw [h.big]
  · rw [h.big]
  · rw [h.big]
  · rw [h.big]; exact fun _ _ => le_rfl
  intro j
  by_cases hij : j = i
  · rw [hij,h.none]; exact fun _ => P3.Stars.Window.zero_le _
  rw [h.off j hij]

lemma Line.rel₂ (h : Line i d e f) : e.Rel f :=
  ⟨h.trim.root,h.trim.coeff,h.trim.base,h.trim.subset,h.trim.spoke_le,
    fun _ => by rw [h.right]⟩

lemma line_one (X Y : Ribbon) (h : X.Trim Y {i}) :
    Line i ⟨X, Y, {i}⟩ (one X) (one Y) :=
  ⟨rfl,h,offset_mem _ (Set.mem_singleton i), fun j hj => by simp [offset,hj],
    offset_one .., funext fun _ => by rw [offset_one,offset_one]⟩

lemma Rel.refl (d : Dart) : d.Rel d :=
  ⟨rfl,rfl,rfl,Finset.Subset.refl _,fun _ _ => le_rfl, fun _ => le_rfl⟩

lemma Rel.word (h : d.Rel e) : d.X.word = e.X.word := by
  simp [Ribbon.word,h.coeff,h.root]

lemma twist_eq (hd : d.Valid C) (s : Finset ℝ) (hs : d.Y.leaves ⊆ s) :
    d.twist = d.X.twist - ∑ i ∈ s, d.back i := by
  unfold twist
  rw [Finset.sum_subset hs (f := d.back) (fun i _ hi => d.back_notMem (mt hd.keys hi))]

namespace Rel

variable (h : d.Rel e) (hd : d.Valid C) (he : e.Valid C)
include h hd he

lemma back_le (i : ℝ) : e.back i ≤ d.back i := by
  unfold back; rw [h.root]
  exact OrderHomClass.monotone _ (show (e.offset i).seam ≤ (d.offset i).seam from
    ((he.offset i).profile_le (hd.offset i)).mpr (h.offset i))

lemma twist_diff (s : Finset ℝ) (hs : d.Y.leaves ⊆ s) (hs' : e.Y.leaves ⊆ s) :
    e.twist - d.twist = ∑ i ∈ s, (d.back i - e.back i) := by
  rw [twist_eq hd s hs, twist_eq he s hs', Finset.sum_sub_distrib,
    show d.X.twist = e.X.twist by simp [Ribbon.twist,h.base]]
  abel

lemma le_shift (i : ℝ) : d.back i - e.back i ≤ e.twist - d.twist := by
  rw [h.twist_diff hd he (insert i (d.Y.leaves ∪ e.Y.leaves))
    (Finset.subset_union_left.trans <| Finset.subset_insert ..)
    (Finset.subset_union_right.trans <| Finset.subset_insert ..)]
  exact Finset.single_le_sum (f := fun j => d.back j - e.back j)
    (fun _ _ => sub_nonneg.mpr (h.back_le hd he _)) (Finset.mem_insert_self ..)

lemma twist_le : d.twist ≤ e.twist :=
  sub_nonneg.mp ((sub_nonneg.mpr (h.back_le hd he 0)).trans (h.le_shift hd he 0))

lemma cuts_le (hi : i ∈ d.X.leaves) :
    (e.cut i).val ≤ (d.cut i).val + (e.twist - d.twist) := by
  rw [hd.coe_cut hi, he.coe_cut (h.leaves hi)]
  have hx : (e.X.cut i).val ≤ (d.X.cut i).val := by
    rw [Ribbon.coe_cut, Ribbon.coe_cut, h.root]
    exact (he.X.spoke (h.leaves hi)).cut_mono i _ (hd.X.spoke hi) (h.spoke i hi)
  calc
    _ ≤ (d.X.cut i).val - e.back i := by gcongr
    _ = (d.X.cut i).val - d.back i + (d.back i - e.back i) := by abel
    _ ≤ _ := add_le_add le_rfl (h.le_shift hd he i)

end Rel

namespace Line

variable (h : Line i d e f)
include h

lemma leaf : i ∈ f.X.leaves := h.trim.leaf (Set.mem_singleton i)

lemma back_off (j) (hj : j ≠ i) : d.back j = e.back j := by
  simp [back,h.off j hj,h.big]

lemma back_right (j) : e.back j = f.back j := by
  simp [back,h.right,h.trim.root]

lemma back_zero : e.back i = 0 := by simp [back,h.none]

lemma back_left (hf : f.Valid C) : d.back i = (f.cut i).val := by
  rw [hf.coe_cut h.leaf, ← h.back_right, h.back_zero, sub_zero]
  simp [back,h.left,h.big,h.trim.root]

lemma cuts_off₁ (j) (hj : j ≠ i) : d.cut j = e.cut j := by
  unfold cut; rw [h.big,h.back_off j hj]

lemma cuts_off₂ (j) (hj : j ≠ i) (hm : j ∈ f.X.leaves) : e.cut j = f.cut j := by
  have : e.X.cut j = f.X.cut j := by
    simp [Ribbon.cut,h.trim.spoke' hm hj,h.trim.root]
  unfold cut; rw [this,h.back_right]

lemma twist₂ (he : e.Valid C) (hf : f.Valid C) : e.twist = f.twist :=
  (sub_eq_zero.mp <| by
    rw [h.rel₂.twist_diff he hf (e.Y.leaves ∪ f.Y.leaves)
      Finset.subset_union_left Finset.subset_union_right]; simp [h.back_right]).symm

variable (hd : d.Valid C) (he : e.Valid C) (hf : f.Valid C)
include hd he hf

lemma twist₁ : d.twist = e.twist - (f.cut i).val := by
  apply (eq_sub_iff_add_eq.mpr ?_)
  rw [add_comm]
  apply eq_sub_iff_add_eq.mp
  rw [h.rel₁.twist_diff hd he (insert i (d.Y.leaves ∪ e.Y.leaves))
    (Finset.subset_union_left.trans <| Finset.subset_insert ..)
    (Finset.subset_union_right.trans <| Finset.subset_insert ..)]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_insert_self ..)
    (fun j _ hj => sub_eq_zero.mpr (h.back_off j hj)), h.back_left hf,h.back_zero,sub_zero]

lemma cuts_add (hi : i ∈ e.X.leaves) : e.cut i = f.cut i + d.cut i := by
  apply Subtype.ext
  change (e.cut i).val = (f.cut i).val + (d.cut i).val
  rw [he.coe_cut hi, hd.coe_cut (h.big.symm ▸ hi), h.big, h.back_zero,h.back_left hf]
  abel

end Line

end Dart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
