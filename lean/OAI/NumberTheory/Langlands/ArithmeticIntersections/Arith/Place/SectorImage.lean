module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CoNear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek

/-! Sector window images of lattices which agree away from the complement. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {u v : R.Place} {A : R.Bundle}
variable {a b : ℝ} {x : u.Lat A} {y : v.Lat A}

/-- If x is connected to y by moves away from v, then their images in
the sector window agree. -/
public theorem SectorOf.image [Grouping R] (hv : v.SectorOf u)
    (h : v.CoNear x.form y.form)
    (hx : x ≤ u.scalarLat A b)
    (hy : y ≤ v.scalarLat A b) :
    (u.partOut v a b A.obj).push ((u.proj a b A.obj).push (x.part b)) =
      (v.proj a b A.obj).push (y.part b) := by
  let B := A.shift u b
  let D := A.shift v b
  let f : Mor B.obj _ := u.proj a b A.obj ≫ₐ u.partOut v a b A.obj
  let g : Mor D.obj _ := v.proj a b A.obj
  have test (N : Form A.gen) (hx : N ≤ B.form) (hy : N ≤ D.form) :
      f.push (B.shadow N) = g.push (D.shadow N) := by
    rw [← B.range_fromForm hx, ← D.range_fromForm hy, ← Mor.range_seq, ← Mor.range_seq]
    refine congrArg Mor.range (hv.api.out_test _ A _ _ ?_ _)
    exact (B.map_fromForm _).trans (D.map_fromForm _).symm
  have hx : x.form ≤ B.form := Lat.le_scalarLat_iff.mp hx
  have hy : y.form ≤ D.form := Lat.le_scalarLat_iff.mp hy
  rw [← Mor.seq_push]
  change f.push (B.shadow x.form) = g.push (D.shadow y.form)
  have hy' := v.isLocal_reduce a b A.obj
  apply le_antisymm
  · obtain ⟨N,nx,ny,e⟩ := h.lower (A := B) hy' f hx
    rw [← e, test _ (nx.trans hx) (ny.trans hy)]
    exact g.push_mono ((D.shadow_le_shadow (ny.trans hy) hy).mpr ny)
  · obtain ⟨N,ny,nx,e⟩ := h.symm.lower (A := D) hy' g hy
    rw [← e, ← test _ (nx.trans hx) (ny.trans hy)]
    exact f.push_mono ((B.shadow_le_shadow (nx.trans hx) hx).mpr nx)

public theorem SectorOf.grow_image [Grouping R] (hv : v.SectorOf u)
    (X : Sb (u.reduce a b A.obj))
    (h : v.CoNear (u.grow a b A X).form y.form)
    (lo : v.scalarLat A (min a b) ≤ y) (hi : y ≤ v.scalarLat A b) :
    v.grow a b A ((u.partOut v a b A.obj).push X) = y := by
  have e := hv.image (a := a) h (u.grow_upper _ _ _ _) hi
  rw [part_grow, (u.proj_epic _ _ _).push_pull] at e
  rw [e, v.grow_push_part _ _ _ _ hi, sup_eq_left.mpr lo]

public theorem CoNear.eq_lat [Grouping R] {x y : v.Lat A} (h : v.CoNear x.form y.form) :
    x = y := by
  obtain ⟨a,b,hx,hy⟩ := x.exists_between_pair y
  have e1 := v.sector_self.image (a := a) CoNear.refl hx.hi hx.hi
  have e2 := v.sector_self.image (a := a) h hx.hi hy.hi
  have e := congrArg (v.grow a b A) (e1.symm.trans e2)
  rw [v.grow_push_part _ _ _ _ hx.hi, v.grow_push_part _ _ _ _ hy.hi, min_eq_left hx.le,
    sup_eq_left.mpr hx.lo, sup_eq_left.mpr hy.lo] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
