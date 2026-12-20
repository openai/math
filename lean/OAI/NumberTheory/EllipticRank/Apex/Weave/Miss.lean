module
public import OAI.NumberTheory.RankCircuits.W.Mesh

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p : Action S K A)
variable {x y : A}

/-- Product contribution vanishes if input sums miss output (and sums confined to
a cell excluding 0). Use separating hyperplane to invoke `p.mul`. -/
lemma mul_miss (u : IsCell U) (v : IsCell V) (w : IsCell W)
    {L : Set C.M} (l : IsCell L) (away : 0 ∉ L)
    (sum : U + V ⊆ L) (d : Disjoint (U+V) W)
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  obtain ⟨f,a,before,after⟩ := geometric_hahn_banach_open
    (u.convex.add v.convex) u.isOpen.add_right w.convex d
  have cell := l.inter_half ((InnerProductSpace.toDual ℝ C.M).symm f) a
    (fun h => (away h).elim)
  refine p.disjoint_range C w cell (disjoint_left.mpr fun k hk hm => ?_)
    (p.mul C u v cell (fun k hk => ⟨sum hk,?_⟩) hx hy)
  · exact (after k hk).not_gt (by
      rw [←InnerProductSpace.toDual_symm_apply]; exact hm.2)
  · rw [mem_half,InnerProductSpace.toDual_symm_apply]
    exact before k hk

/-- Even if inputs not bounded away from zero: split high/low;
high-plus-anything away from zero, low-plus-low too low. -/
lemma mul_miss_above (u : IsCell U) (v : IsCell V) (w : IsCell W)
    (d : Disjoint (U+V) W)
    {a : ℝ} (ha : 0 < a) (high : W ⊆ C.above a)
    (ux : U ⊆ C.above (-(a/4))) (vy : V ⊆ C.above (-(a/4)))
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  let L := C.below (a/2)
  let H := C.above (a/2)

  have h := (half_pos ha).ne'
  have xl : IsCell (U ∩ L) := u.inter (C.below_cell h)
  have yl : IsCell (V ∩ L) := v.inter (C.below_cell h)
  have xh : IsCell (U ∩ H) := u.inter (C.above_cell h)
  have yh : IsCell (V ∩ H) := v.inter (C.above_cell h)
  have q : 0 < a/4 := by positivity
  have away : 0 ∉ C.above (a/4) := q.le.not_gt
  have arith : a/4 = a/2 + -(a/4) := by ring
  rw [←hx,←p.hcut C u h,add_mul,map_add]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  have zero : p.e C W (p.e C (U ∩ H) x * y) = 0 := by
    refine mul_miss p xh v w (C.above_cell q.ne') away ?_
      (d.mono_left (add_subset_add inter_subset_left Subset.rfl))
      (p.idempotent C xh x) hy
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact arith.trans_lt (add_lt_add hx'.2 (vy hy'))
  rw [zero,neg_zero,←hy,←p.hcut C v h,mul_add,map_add]
  convert add_zero (0 : A) using 2
  · refine p.disjoint_range C w (C.below_cell ha.ne')
      (disjoint_left.mpr fun k hw hl => lt_asymm (show k.fst < a from hl) (high hw))
      (p.mul C xl yl (C.below_cell ha.ne') ?_
        (p.idempotent C xl _) (p.idempotent C yl _))
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact (add_lt_add hx'.2 hy'.2).trans_eq (add_halves a)
  · refine mul_miss p xl yh w (C.above_cell q.ne') away ?_
      (d.mono_left (add_subset_add inter_subset_left inter_subset_left))
      (p.idempotent C xl _) (p.idempotent C yh _)
    rintro _ ⟨_,hx',_,hy',rfl⟩
    exact (arith.trans (add_comm ..)).trans_lt (add_lt_add (ux hx'.1) hy'.2)

/-- Product contribution vanishes if window sums miss output. -/
lemma mul_miss_window (u : C.Window U) (v : C.Window V) (w : IsCell W)
    (d : Disjoint (U+V) W)
    (hx : p.e C U x = x) (hy : p.e C V y = y) :
    p.e C W (x*y) = 0 := by
  obtain ⟨a,ha⟩ := u.bounded
  obtain ⟨b,hb⟩ := v.bounded
  have pos := add_pos a.pos b.pos
  refine mul_miss p u.cell v.cell w (C.above_cell pos.ne') pos.le.not_gt ?_ d hx hy
  rintro _ ⟨_,hu,_,hv,rfl⟩
  exact add_lt_add (ha hu).1 (hb hv).1

end OAI.NumberTheory.EllipticRank.Apex
