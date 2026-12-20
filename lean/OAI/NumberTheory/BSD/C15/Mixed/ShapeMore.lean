module

public import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.C13.Frame.Defs
public import OAI.NumberTheory.BSD.C15.Mixed.Shape

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.Mixed

namespace Shape

/-- A pair of valid shapes differing by the given width. Where we can use
the module action. -/
structure Diff (s t : Shape) (d : Width) : Prop where
  left : s.Valid
  right : t.Valid
  same : s.Same t
  diff : t.w - s.w = d

/-- A pair of valid shapes differing only in their marker block.
Where we can use literal horizontal multipliers. -/
structure Step (s t : Shape) (d : Width) : Prop extends s.Diff t d where
  marker : d.In s.z

/-- Compatibility to form a tensor product. -/
structure Join (s t r : Shape) : Prop where
  left : s.Valid
  right : t.Valid
  apart : s.Apart t
  sum : s + t = r

/-- Compatibility to split as pure markers times auxiliaries. -/
structure Pure (s : Shape) (m n : Width) : Prop extends Frame s.z s.u where
  mz : GoodWidthIn s.z m
  nu : GoodWidthIn s.u n
  eq : s.w = m + n

/-- Shape a translated diagonal plus an auxiliary remainder `R`. -/
structure Center (s : Shape) (a : Axis → ℚ) (p : Axis → MarkRow) (R : Width) : Prop
    extends Frame s.z s.u where
  pos : ∀ i ∈ s.z, 0 < a i
  pts : ∀ i ∈ s.z, GoodRowIn s.u .E (p i)
  aux : GoodWidthIn s.u R
  form : s.w = (∑ i ∈ s.z, a i • FMat.outer (i.row - p i)) + R

end Shape

namespace Frame

variable {z u z' u' : Scope}

/-- Split scope of a frame. -/
def split (h : Frame z u) : Split (z ∪ u) :=
  ⟨z, Finset.subset_union_left, h.unif⟩

@[simp] lemma split_m (h : Frame z u) : h.split.m = z := rfl

@[simp] lemma split_u (h : Frame z u) : h.split.u = u := by
  ext i
  rw [Split.mem_u, split_m, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_left h.2, fun hi =>
    ⟨Or.inr hi, Finset.disjoint_right.mp h.disj hi⟩⟩

lemma split_mm {s : Shape} (h : Frame s.z s.u) :
    h.split.mm s.w = s.marker := by
  rw [Split.mm_def, split_m, Shape.marker, pullW, projW]
  rw [FMat.star_proj]
  rfl

lemma split_pos {s : Shape} (h : Frame s.z s.u) :
    h.split.pos s.w ↔ s.Good := by
  constructor
  · intro hp
    refine ⟨⟨h, hp.good⟩, ?_⟩
    simpa only [split_m, map_zero, sub_zero, h.split_mm] using hp.pd
  · intro hg
    exact ⟨hg.valid, by rw [map_zero, sub_zero, h.split_mm, split_m]; exact hg.pd⟩

lemma center {s : Shape} (h : Frame s.z s.u)
    {a : Axis → ℚ} {p : Axis → MarkRow} {R : Width}
    (ha : h.split.Positive a) (hp : h.split.Centers p) (hR : GoodWidthIn s.u R)
    (hw : s.w = h.split.center a p + R) :
    s.Center a p R :=
  ⟨h, ha, by simpa [Split.Centers] using hp, hR, hw⟩

lemma empty : Frame ∅ ∅ where
  disj := by simp
  unif := by simp [Uniform, AllDiv]

lemma mono (h : Frame z u) (hz : z' ⊆ z) (hu : u' ⊆ u) : Frame z' u' where
  disj := h.disj.mono hz hu
  unif := h.unif.mono (Finset.union_subset_union hz hu)

lemma union (h : Frame z u) (h' : Frame z' u')
    (d : Disjoint (z ∪ u) (z' ∪ u')) :
    Frame (z ∪ z') (u ∪ u') where
  disj := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right] at d ⊢
    exact ⟨⟨h.disj, d.1.2⟩, ⟨d.2.1.symm, h'.disj⟩⟩
  unif := by
    rw [show z ∪ z' ∪ (u ∪ u') = z ∪ u ∪ (z' ∪ u') from sup_sup_sup_comm ..]
    exact ⟨fun _ hi => (Finset.mem_union.mp hi).elim (h.unif.1 ·) (h'.unif.1 ·),
      fun _ hi => (Finset.mem_union.mp hi).elim (h.unif.2 ·) (h'.unif.2 ·)⟩

lemma row_z (h : Frame z u) {i : Axis} (hi : i ∈ z) :
    GoodRowIn z .E i.row :=
  .axis hi (h.unif_z.1 hi) (h.unif_z.2 hi)

lemma row_u (h : Frame z u) {i : Axis} (hi : i ∈ u) :
    GoodRowIn u .E i.row :=
  .axis hi (h.unif_u.1 hi) (h.unif_u.2 hi)

end Frame

namespace Shape

variable {s s' t t' r r' : Shape} {d e m n : Width}

lemma Good.split_pos (h : s.Good) : h.split.pos s.w :=
  h.toFrame.split_pos.mpr h

section

variable {a : Axis → ℚ} {p : Axis → MarkRow} {R : Width}

lemma Center.positive (h : s.Center a p R) : h.split.Positive a := h.pos

lemma Center.centers (h : s.Center a p R) : h.split.Centers p := by
  simpa [Split.Centers] using h.pts

lemma Center.aux' (h : s.Center a p R) : GoodWidthIn h.split.u R := by
  simpa using h.aux

lemma Center.split_center (h : s.Center a p R) :
    s.w = h.split.center a p + R := h.form

end

lemma Valid.zero : (0 : Shape).Valid := ⟨.empty, .zero⟩

lemma Valid.add (hs : s.Valid) (ht : t.Valid) (h : s.Apart t) : (s + t).Valid where
  toFrame := hs.union ht.toFrame h
  valid := by
    rw [add_w, add_scope]
    exact .add (hs.valid.mono Finset.subset_union_left) (ht.valid.mono Finset.subset_union_right)

lemma Valid.inc (hs : s.Valid) (hd : GoodWidthIn s.scope d) : (s.inc d).Valid :=
  ⟨hs.toFrame, hs.valid.add hd⟩

lemma Valid.dec (hs : s.Valid) (hd : GoodWidthIn s.scope d) : (s.dec d).Valid :=
  ⟨hs.toFrame, hs.valid.sub hd⟩

lemma Valid.inc_z (hs : s.Valid) (hd : GoodWidthIn s.z d) : (s.inc d).Valid :=
  hs.inc (hd.mono s.sub_z)

lemma Valid.dec_z (hs : s.Valid) (hd : GoodWidthIn s.z d) : (s.dec d).Valid :=
  hs.dec (hd.mono s.sub_z)

lemma Valid.inc_u (hs : s.Valid) (hd : GoodWidthIn s.u d) : (s.inc d).Valid :=
  hs.inc (hd.mono s.sub_u)

lemma Valid.dec_u (hs : s.Valid) (hd : GoodWidthIn s.u d) : (s.dec d).Valid :=
  hs.dec (hd.mono s.sub_u)

lemma Pure.valid (h : s.Pure m n) : s.Valid where
  toFrame := h.toFrame
  valid := h.eq.symm ▸ (h.mz.mono s.sub_z).add (h.nu.mono s.sub_u)

lemma Pure.zero : (0 : Shape).Pure 0 0 := ⟨.empty, .zero, .zero, (zero_add _).symm⟩

lemma Valid.join (hs : s.Valid) (ht : t.Valid) (h : s.Apart t) : s.Join t (s + t) :=
  ⟨hs, ht, h, rfl⟩

namespace Join

variable (h : s.Join t r)

include h

lemma symm : t.Join s r :=
  ⟨h.right, h.left, h.apart.symm, (add_comm t s).trans h.sum⟩

lemma valid : r.Valid :=
  h.sum ▸ h.left.add h.right h.apart

lemma z : r.z = s.z ∪ t.z := congrArg Shape.z h.sum.symm
lemma u : r.u = s.u ∪ t.u := congrArg Shape.u h.sum.symm
lemma w : r.w = s.w + t.w := congrArg Shape.w h.sum.symm
lemma scope : r.scope = s.scope ∪ t.scope := by rw [← h.sum, add_scope]

lemma z_left : s.z ⊆ r.z := h.z.symm ▸ Finset.subset_union_left
lemma u_left : s.u ⊆ r.u := h.u.symm ▸ Finset.subset_union_left
lemma scope_left : s.scope ⊆ r.scope := h.scope.symm ▸ Finset.subset_union_left
lemma z_right : t.z ⊆ r.z := h.symm.z_left
lemma u_right : t.u ⊆ r.u := h.symm.u_left
lemma scope_right : t.scope ⊆ r.scope := h.symm.scope_left

lemma pure (hs : s.Pure m n) (ht : t.Pure d e) : r.Pure (m + d) (n + e) where
  toFrame := h.valid.toFrame
  mz := (hs.mz.mono h.z_left).add (ht.mz.mono h.z_right)
  nu := (hs.nu.mono h.u_left).add (ht.nu.mono h.u_right)
  eq := by rw [h.w, hs.eq, ht.eq, add_add_add_comm]

lemma inc (hd : GoodWidthIn s.scope d) (he : GoodWidthIn t.scope e) :
    (s.inc d).Join (t.inc e) (r.inc (d + e)) :=
  ⟨h.left.inc hd, h.right.inc he, h.apart, by rw [inc_add_inc, h.sum]⟩

lemma dec (hd : GoodWidthIn s.scope d) (he : GoodWidthIn t.scope e) :
    (s.dec d).Join (t.dec e) (r.dec (d + e)) :=
  ⟨h.left.dec hd, h.right.dec he, h.apart, by rw [dec_add_dec, h.sum]⟩

lemma inc_left (hd : GoodWidthIn s.scope d) : (s.inc d).Join t (r.inc d) :=
  ⟨h.left.inc hd, h.right, h.apart, by rw [inc_add, h.sum]⟩

lemma dec_left (hd : GoodWidthIn s.scope d) : (s.dec d).Join t (r.dec d) :=
  ⟨h.left.dec hd, h.right, h.apart, by rw [dec_add, h.sum]⟩

lemma inc_right (hd : GoodWidthIn t.scope d) : s.Join (t.inc d) (r.inc d) :=
  (h.symm.inc_left hd).symm
lemma dec_right (hd : GoodWidthIn t.scope d) : s.Join (t.dec d) (r.dec d) :=
  (h.symm.dec_left hd).symm

end Join

namespace Diff

lemma refl (hs : s.Valid) : s.Diff s 0 :=
  ⟨hs, hs, .refl _, sub_self _⟩

lemma inc (hs : s.Valid) (hd : GoodWidthIn s.scope d) : s.Diff (s.inc d) d :=
  ⟨hs, hs.inc hd, .refl s, add_sub_cancel_left ..⟩

lemma dec (hs : s.Valid) (hd : GoodWidthIn s.scope d) : (s.dec d).Diff s d :=
  ⟨hs.dec hd, hs, .refl s, sub_sub_cancel ..⟩

variable (h : s.Diff t d)

include h

lemma symm : t.Diff s (-d) :=
  ⟨h.right, h.left, h.same.symm, by rw [← h.diff, neg_sub]⟩

lemma trans (h' : t.Diff r e) : s.Diff r (d + e) :=
  ⟨h.left, h'.right, h.same.trans h'.same,
    by rw [add_comm, ← h.diff, ← h'.diff, sub_add_sub_cancel]⟩

lemma inc_eq : s.inc d = t := h.diff ▸ h.same.inc_sub
lemma dec_eq : t.dec d = s := h.diff ▸ h.same.symm.dec_sub

lemma width : GoodWidthIn s.scope d := by
  rw [← h.diff]
  exact .sub (h.same.scope.symm ▸ h.right.valid) h.left.valid

lemma width' : GoodWidthIn t.scope d := h.same.scope ▸ h.width

lemma shift (he : GoodWidthIn s.scope e) : (s.inc e).Diff (t.inc e) d :=
  ⟨h.left.inc he, h.right.inc (h.same.scope ▸ he), h.same,
    by simpa [inc_w] using h.diff⟩

lemma unshift (he : GoodWidthIn s.scope e) : (s.dec e).Diff (t.dec e) d := by
  rw [← inc_neg, ← inc_neg]
  exact h.shift he.neg

lemma add (h' : s'.Diff t' e) (hd : s.Apart s') :
    (s + s').Diff (t + t') (d + e) :=
  ⟨h.left.add h'.left hd, h.right.add h'.right (hd.congr h.same h'.same), h.same.add h'.same,
    by rw [add_w, add_w, add_sub_add_comm, h.diff, h'.diff]⟩

end Diff

namespace Step

lemma refl (hs : s.Valid) : s.Step s 0 := ⟨.refl hs, .zero⟩

lemma inc (hs : s.Valid) (hd : GoodWidthIn s.z d) : s.Step (s.inc d) d :=
  ⟨.inc hs (hd.mono s.sub_z), hd.2⟩

lemma dec (hs : s.Valid) (hd : GoodWidthIn s.z d) : (s.dec d).Step s d :=
  ⟨.dec hs (hd.mono s.sub_z), hd.2⟩

variable (h : s.Step t d)
include h

lemma mark : GoodWidthIn s.z d := ⟨h.width.1, h.marker⟩
lemma mark' : GoodWidthIn t.z d := h.same.1 ▸ h.mark

lemma symm : t.Step s (-d) :=
  ⟨h.toDiff.symm, h.mark'.neg.2⟩

lemma trans (h' : t.Step r e) : s.Step r (d + e) :=
  ⟨h.toDiff.trans h'.toDiff, (h.mark.add (h.same.1.symm ▸ h'.mark)).2⟩

lemma shift (he : GoodWidthIn s.scope e) : (s.inc e).Step (t.inc e) d :=
  ⟨h.toDiff.shift he, h.marker⟩

lemma unshift (he : GoodWidthIn s.scope e) : (s.dec e).Step (t.dec e) d :=
  ⟨h.toDiff.unshift he, h.marker⟩

lemma add (h' : s'.Step t' e) (hd : s.Apart s') :
    (s + s').Step (t + t') (d + e) where
  toDiff := h.toDiff.add h'.toDiff hd
  marker := by
    rw [add_z]
    exact ((h.mark.mono Finset.subset_union_left).add
      (h'.mark.mono Finset.subset_union_right)).2

lemma pure (hs : s.Pure m n) : t.Pure (m + d) n where
  toFrame := h.right.toFrame
  mz := h.same.1 ▸ hs.mz.add h.mark
  nu := h.same.2 ▸ hs.nu
  eq := by rw [← h.inc_eq, inc_w, hs.eq, add_right_comm]

end Step

section Sums

variable {ι : Type*} {I : Finset ι} {f g : ι → Shape} {d e : ι → Width}

/-- Induction on an external product of shapes. -/
@[elab_as_elim] theorem apart_induction
    (I : Finset ι) (P : ι → Prop) (hp : ∀ i ∈ I, P i)
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j))
    [DecidableEq ι] {motive : Finset ι → Prop}
    (empty : motive ∅)
    (insert : ∀ i (J : Finset ι), i ∉ J → P i → (∀ j ∈ J, P j) →
      (J : Set ι).Pairwise (fun i j => (f i).Apart (f j)) →
      (f i).Apart (∑ j ∈ J, f j) → motive J → motive (insert i J)) :
    motive I := by
  induction I using Finset.induction_on with
  | empty => exact empty
  | insert i J hi ih =>
    rw [Finset.forall_mem_insert] at hp
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    apply insert _ _ hi hp.1 hp.2 hd.1 _ (ih hp.2 hd.1)
    rw [apart_sum_right]
    exact fun j hj => (hd.2 j hj (fun e => hi (e.symm ▸ hj))).1

lemma Valid.sum (h : ∀ i ∈ I, (f i).Valid)
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).Valid := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · rw [Finset.sum_empty]; exact .zero
  · intro i J hi hv _ _ ha ih
    rw [Finset.sum_insert hi]
    exact hv.add ih ha

lemma Pure.sum (h : ∀ i ∈ I, (f i).Pure (d i) (e i))
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).Pure (∑ i ∈ I, d i) (∑ i ∈ I, e i) := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · simp only [Finset.sum_empty]; exact .zero
  · intro i J hi hv _ _ ha ih
    simp only [Finset.sum_insert hi]
    exact (hv.valid.join ih.valid ha).pure hv ih

lemma Diff.sum (h : ∀ i ∈ I, (f i).Diff (g i) (d i))
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).Diff (∑ i ∈ I, g i) (∑ i ∈ I, d i) := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · simp only [Finset.sum_empty]; exact .refl .zero
  · intro i J hi hv _ _ ha ih
    simp only [Finset.sum_insert hi]
    exact hv.add ih ha

lemma Step.sum (h : ∀ i ∈ I, (f i).Step (g i) (d i))
    (hd : (I : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i ∈ I, f i).Step (∑ i ∈ I, g i) (∑ i ∈ I, d i) := by
  classical
  refine apart_induction I _ h hd ?_ ?_
  · simp only [Finset.sum_empty]; exact .refl .zero
  · intro i J hi hv _ _ ha ih
    simp only [Finset.sum_insert hi]
    exact hv.add ih ha

variable [Fintype ι]

lemma Valid.sum_univ (h : ∀ i, (f i).Valid)
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).Valid :=
  Valid.sum (fun i _ => h i) (fun _ _ _ _ e => hd e)

lemma Pure.sum_univ (h : ∀ i, (f i).Pure (d i) (e i))
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).Pure (∑ i, d i) (∑ i, e i) :=
  Pure.sum (fun i _ => h i) (fun _ _ _ _ e => hd e)

lemma Diff.sum_univ (h : ∀ i, (f i).Diff (g i) (d i))
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).Diff (∑ i, g i) (∑ i, d i) :=
  Diff.sum (fun i _ => h i) (fun _ _ _ _ e => hd e)

lemma Step.sum_univ (h : ∀ i, (f i).Step (g i) (d i))
    (hd : Pairwise fun i j => (f i).Apart (f j)) :
    (∑ i, f i).Step (∑ i, g i) (∑ i, d i) :=
  Step.sum (fun i _ => h i) (fun _ _ _ _ e => hd e)

end Sums

end Shape
end OAI.NumberTheory.BSD.Mixed
