module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SupportInter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Slides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.PlacedPair

/-!
# Fusion stays over its wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}
variable [s.Good]

namespace Split
variable (j : M.Split z)

include s in
theorem fuse_placed {a b : Word} (e : a.Placement) (f : b.Placement)
    (h : Disjoint e.range f.range) (he : e.range ⊆ z) (hf : f.range ⊆ zᶜ)
    (x : v.system (M.wordRow a)) (y : v.system (M.wordRow b)) :
    j.fuse (M.placedPt e x) (M.placedPt f y) =
      M.placedPt (e.pair f h) (M.pairWord x y) := by
  have sl := j.slides_left (s := s) .rfl (M.placedPt f y)
  have k := sl.installed e he x
  simp only [Cell.pt_zero, j.fuse_zero_left (Reach.placed (s := s) f hf y)] at k
  exact k.unique (M.stamp_pair e f h x y)

theorem cell_reach {a b} (ha : a ⊆ z) (hb : b ⊆ zᶜ)
    (x : M.Cell s a) (y : M.Cell s b) : M.Reach s (a ∪ b) (j.fuse x.pt y.pt) := by
  have h₀ : M.Reach s (a ∪ b) (j.fuse 0 y.pt) := by
    rw [j.fuse_zero_left (y.reached.mono hb)]
    exact y.reached.mono Set.subset_union_right
  have sl := j.slides_left (s := s) ha y.pt
  refine Cell.maps_reach sl.similarity h₀ ?_ ?_ x
  · intro p hp t
    exact sl.sun_reach hp t h₀ (hp.mono Set.subset_union_left)
  · intro A e he u
    have r := j.slides_right (s := s) hb (M.placedPt e u)
    have hu : M.Reach s a (M.placedPt e u) := .placed e he _
    have h : M.Reach s (a ∪ b) (j.fuse (M.placedPt e u) 0) := by
      rw [j.fuse_zero_right (hu.mono ha)]
      exact hu.mono Set.subset_union_left
    refine Cell.maps_reach r.similarity h ?_ ?_ y
    · intro p hp t
      exact r.sun_reach hp t h (hp.mono Set.subset_union_right)
    · intro B f hf u'
      have d : Disjoint e.range f.range := disjoint_compl_right.mono (he.trans ha) (hf.trans hb)
      rw [Cell.pt_placed, j.fuse_placed (s := s) e f d (he.trans ha) (hf.trans hb)]
      exact .placed _ (by rw [Word.Placement.range_pair]; exact Set.union_subset_union he hf) _

private theorem fuse_common (k : M.Split w) {a} (ha : a ⊆ z) (ha' : a ⊆ w)
    {x y} (hx : M.Reach s a x) (hy : M.Reach s zᶜ y) (hy' : M.Reach s wᶜ y) :
    j.fuse x y = k.fuse x y :=
  (j.slides_left (s := s) ha y).unique (k.slides_left ha' y)
    ((j.fuse_zero_left hy).trans (k.fuse_zero_left hy').symm) ⟨_,hx⟩

theorem fuse_eq (k : M.Split w) {x y : M.Ref s}
    (hx : M.Reach s z x.pt) (hy : M.Reach s zᶜ y.pt)
    (hx' : M.Reach s w x.pt) (hy' : M.Reach s wᶜ y.pt) :
    j.fuse x.pt y.pt = k.fuse x.pt y.pt := by
  obtain ⟨a,ha,la,ra⟩ := hx.exists_small
  obtain ⟨a',ha',la',ra'⟩ := hx'.exists_small
  obtain ⟨b,hb,lb,rb⟩ := hy.exists_small
  obtain ⟨b',hb',lb',rb'⟩ := hy'.exists_small
  have lt : Local (b ∩ b') := lb.subset Set.inter_subset_left
  have d : Disjoint (a ∪ a') (b ∩ b') :=
    Set.disjoint_left.mpr (by
      rintro _ (h|h) i
      exacts [hb i.1 (ha h), hb' i.2 (ha' h)])
  obtain ⟨c,hc,hc',h,i⟩ := exists_zone (la.union la') lt d
  obtain ⟨m⟩ := M.quality.split hc hc'
  have r := reach_of_lives hc' (x := y)
    ⟨_,i,lt,rb.supports.inter rb'.supports lb lb'⟩
  exact (j.fuse_common m ha (Set.union_subset_iff.mp h).1 ra hy r).trans
    (m.fuse_common k (Set.union_subset_iff.mp h).2 ha' ra' r hy')

end Split

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
