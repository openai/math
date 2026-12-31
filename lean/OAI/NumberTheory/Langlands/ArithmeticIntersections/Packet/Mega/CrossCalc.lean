module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.CrossShot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutDirect
import OAI.NumberTheory.Langlands.RawPP.Hom.ArrayHom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ReturnJCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CrossDegree

/-! # Computing cross prices via three shots -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith Mat
open scoped Pointwise

theorem cross_calc [LMS.JTheory.{0}] [Port.Observe] {R : Arith} {W : Wires R}
    {M : Mega W} [M.Quality] {z : Set Wire}
    (c : M.Split z) {g : M.space.Gauge} (r : M.Realizes g)
    {U V X Y : Cut M.space} (hX : X ≤ U) (hY : Y ≤ V)
    (hu : g.cut U ≠ ⊤) (hv : g.cut V ≠ ⊤) (hx : g.cut X ≠ ⊤) (hy : g.cut Y ≠ ⊤)
    {a b d : Mat} [Nonempty (Idx a)] [Nonempty (Idx b)] [Nonempty (Idx d)]
    {e : Frame a} {f : Frame b} {w : Frame d} {A B : Row M.S.B}
    {i : BPort A.bdl (M.hub.array a)}
    {j : BPort B.bdl (M.hub.array b)}
    {k : BPort (A * B).bdl (M.hub.array d)}
    {x u : A.bdl.Cut} {y h : B.bdl.Cut}
    (su : Shot e A i U u) (sx : Shot e A i X x)
    (sv : Shot f B j V h) (sy : Shot f B j Y y)
    (sc : Shot w (A * B) k (X ⊗ᵤ V ⊔ U ⊗ᵤ Y) (x.tensor h ⊔ u.tensor y))
    (link : ∀ [LMS.CompletionTheory.{0}] (v : M.S.Place)
        (p : v.system c.tillL) (q : v.system c.tillR),
      ∃ l : v.system A, ∃ m : v.system B,
        v.expand a (c.pointL p) = i.sys v l ∧
        v.expand b (c.pointR q) = j.sys v m ∧
        v.expand d (c.pointLR p q) = k.sys v (v.system.mul l m)) :
    Cross c g U V X Y := by
  have hxu := (sx.le su).mpr hX
  have hyv := (sy.le sv).mpr hY
  constructor
  · rw [← neg_neg (g.cut _ : EReal), ← sc.neg_height r]
    have eq := Bundle.d_cross_formula hxu hyv (sx.d_real r hx) (sy.d_real r hy)
      (su.d_real r hu) (sv.d_real r hv)
    refine (congrArg Neg.neg eq).trans ?_
    rw [← EReal.coe_neg, EReal.coe_eq_coe_iff, ← sx.rank, ← sy.rank, ← su.rank, ← sv.rank]
    simp only [show ∀ (D : M.S.Bundle) (x : D.Cut), Ranked.rk x = M.S.rank x.obj from fun _ _ => rfl]
    ring
  · intro _ v s _ p q
    obtain ⟨l,m,hl,hm,hlm⟩ := link v p q
    rw [sx.prize s hl, su.prize s hl, sy.prize s hm, sv.prize s hm, sc.prize s hlm,
      ← sx.rank, ← su.rank, ← sy.rank, ← sv.rank]
    exact s.returnJ_cross A B hxu hyv (sx.rat r hx) (sy.rat r hy) (su.rat r hu) (sv.rat r hv) l m

variable {R : Arith} {W : Wires R} {M : Mega W} [M.Quality] {z : Set Wire}

/-- Interface to packing a tensor into a product frame. -/
structure ArrayZip (c : M.Split z) (a b : Mat) [Nonempty (Idx a)] [Nonempty (Idx b)]
    [Nonempty (Idx (Mat.prod a b))] where
  port : BPort (c.tillL.array a * c.tillR.array b).bdl (M.hub.array (Mat.prod a b))
  dim : (M.hub.array (Mat.prod a b)).rank = (c.tillL.array a * c.tillR.array b).dim
  rect (x : (c.tillL.array a).bdl.Cut) (y : (c.tillR.array b).bdl.Cut)
      (p : M.hub.arrayPP.pred a) (q : M.hub.arrayPP.pred b) :
    (c.inl.arrayB a).cut x = M.hub.arrayCut a p →
    (c.inr.arrayB b).cut y = M.hub.arrayCut b q →
    port.cut (x.tensor y) = M.hub.arrayCut _ (M.hub.arrayPP.rect p q)
  point [LMS.CompletionTheory.{0}] (v : M.S.Place)
      (p : v.system c.tillL) (q : v.system c.tillR) :
    v.expand (Mat.prod a b) (c.pointLR p q) =
      port.sys v (v.system.mul (v.expand a p) (v.expand b q))

private theorem shot_tensor {c : M.Split z} {a b : Mat} [Nonempty (Idx a)] [Nonempty (Idx b)]
    [Nonempty (Idx (Mat.prod a b))] {e : Frame a} {f : Frame b}
    (t : ArrayZip c a b) (h : DirectKeys e.range f.range)
    {X Y : Cut M.space}
    {x : (c.tillL.array a).bdl.Cut} {y : (c.tillR.array b).bdl.Cut}
    (hx : Shot e (c.tillL.array a) (c.inl.arrayB a) X x)
    (hy : Shot f (c.tillR.array b) (c.inr.arrayB b) Y y) :
    Shot h.frame _ t.port (X ⊗ᵤ Y) (x.tensor y) := by
  obtain ⟨p,rfl,hp⟩ := hx.showCut
  obtain ⟨q,rfl,hq⟩ := hy.showCut
  rw [Cut.tensor_place_of h]
  refine ⟨hx.neutral.tensor hy.neutral, t.dim, _, rfl, ?_⟩
  rw [M.rep.app_rect]
  exact t.rect x y _ _ hp hq

private theorem pick_frame {S : Space} {U : Cut S} (su : LocatedIn z U) :
    ∃ (a : Mat) (_ : Nonempty (Idx a)) (e : Frame a),
      U.In e.range ∧ e.range ⊆ Key.zone z ∧ (U.Bare → e.range ⊆ {k | k.2 = 0}) := by
  classical
  obtain ⟨s,hs,hsz,hu⟩ := su
  have h := (Cut.in_iff.mp (hu.zone hs)).trans (Key.zone_mono hsz)
  let K := insert 0 U.keys
  refine ⟨Mat.keys K, ⟨(⟨0, Finset.mem_insert_self ..⟩ : ↥K)⟩, Frame.keys K, ?_⟩
  rw [Frame.range_keys, Cut.in_iff]
  rw [show ↑K = insert 0 (↑U.keys : Set Key) from Finset.coe_insert ..]
  exact ⟨Set.subset_insert ..,
    Set.insert_subset (by simp [Key.zone]) h,
    fun hb => Set.insert_subset rfl (Cut.in_iff.mp hb)⟩

theorem haveCross_of [LMS.JTheory.{0}] [Port.Observe]
    (zip : ∀ {R : Arith} {W : Wires R} {M : Mega W} [M.Quality] {z : Set Wire}
      (c : M.Split z) (a b : Mat) [Nonempty (Idx a)] [Nonempty (Idx b)]
      [Nonempty (Idx (Mat.prod a b))], Nonempty (ArrayZip c a b)) : HaveCross := by
  constructor
  intro R W M _ z c g r U V X Y hX hY hab su sv sx sy hu hv hx hy
  obtain ⟨a,ha,e,hu',he,be⟩ := pick_frame su
  obtain ⟨b,hb,f,hv',hf,bf⟩ := pick_frame sv
  have h : DirectKeys e.range f.range := by
    cases hab with
    | inl bu =>
      exact ((DirectKeys.zone disjoint_compl_left).mono hf (Set.subset_inter he (be bu))).symm
    | inr bv =>
      exact (DirectKeys.zone disjoint_compl_right).mono he (Set.subset_inter hf (bf bv))
  obtain ⟨x,sx'⟩ := Side.exists_shot (A := c.tillL) (i := c.inl) c.sideL sx (hu'.of_le hX)
  obtain ⟨u,su'⟩ := Side.exists_shot (A := c.tillL) (i := c.inl) c.sideL su hu'
  obtain ⟨y,sy'⟩ := Side.exists_shot (A := c.tillR) (i := c.inr) c.sideR sy (hv'.of_le hY)
  obtain ⟨v,sv'⟩ := Side.exists_shot (A := c.tillR) (i := c.inr) c.sideR sv hv'
  have : Nonempty (Idx (Mat.prod a b)) := ⟨Mat.pair ha.some hb.some⟩
  obtain ⟨t⟩ := zip c a b
  refine cross_calc c r hX hY hu hv hx hy su' sx' sv' sy'
    ((shot_tensor t h sx' sv').sup (shot_tensor t h su' sy')) ?_
  intro _ v p q
  exact ⟨_,_, v.expand_sys _ (B := M.hub.row M.quality.pos) c.inl p,
    v.expand_sys _ (B := M.hub.row M.quality.pos) c.inr q,
    t.point v p q⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
