module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.MapTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Tensor
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Batched
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-!
Boost a slide by a seed (the primitive tensor case).

From an old sliced interval and a cut in a right factor, make a
boosted slice. In generic cuts, keep the lower endpoint of the
old tensored by that whole factor. The upper endpoint then
has a simple lattice formula. This gives an inclusion into the
whole-factor product slice, with identical lower endpoint.
So when the inclusion tends to the identity (on the new
generic link), the new slice aligns.

This also handles the "boosted" condition in preparation for
vertical extension (see PrepTheory): there the choice of
padding compensates for put-prices at those lower endpoints.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

namespace Diag
open Sheet Coh Filter

section
variable {W : Coh} [W.Here] {s : W.C.Slice} {A : W.C.Ob} {x : W.G.Cut}

@[expose] public def boostSlice (s : W.C.Slice) (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  (s * A.whole).thenDo (s.obj.whole * W.preSlice A x)

omit [W.Here] in
theorem satBoost (hs : W.Sat s) (hx : W.Reg A x) : W.Sat (boostSlice s A x) :=
  (hs.mul hx.bundle.whole).thenDo (hs.obj.whole.mul hx.preSlice) rfl

local notation "η" => W.η.slice
local notation "b" => W.η.ob

theorem flatBoost (hs : W.Sat s) (hx : W.Reg A x) :
    (η s * (b A).whole).Flatten ((η s).obj.whole * (b A).subSlice x)
      (η (boostSlice s A x)) := by
  have h := ((hs.mul hx.bundle.whole).valid.flatten
    (hs.obj.whole.mul hx.preSlice).valid rfl).map W.η
  rw [eta_rhs hs hx.bundle, hs.obj.whole.eta_mul hx.preSlice,
    eta_whole, hx.eta_preSlice] at h
  exact h

public theorem loBoost (hs : W.Sat s) (hx : W.Reg A x) :
    (η (boostSlice s A x)).lo = (η s).lo * (b A).full := by
  rw [(flatBoost hs hx).lo, (Ob.valid_subSlice ..).lo_whole_mul]
  simp [hs.eta.lo_mul_whole]

theorem hiBoost (hs : W.Sat s) (hx : W.Reg A x) :
    (η (boostSlice s A x)).hi = (η s).hi * x ⊔ (η s).lo * (b A).full := by
  rw [(flatBoost hs hx).hi, Slice.hi_mul, Ob.hi_whole, Ob.hi_subSlice hx.le,
    hs.eta.pull_mul (Ob.valid_whole _) le_rfl hx.le,
    hs.eta.pull_full, Ob.pull_whole, inf_eq_left.mpr hx.le,
    hs.eta.lo_mul_whole]

theorem over_sub {C : Sheet} [C.Reg] (X : C.Ob) (x : C.Cut) :
    (X.subSlice x).Over X.whole X.id (X.incl x) := by
  refine ⟨X.valid_subSlice _, X.valid_whole, ⟨rfl, rfl⟩,
    X.incl_on x, X.incl x, X.incl_on x, rfl, ?_⟩
  change X.incl x ⊚ (X.sub x).id = X.id ⊚ X.incl x
  rwₒ [Arr.comp_id, Arr.id_comp]

theorem overBoost (hs : W.Sat s) (hx : W.Reg A x) :
    (η (boostSlice s A x)).Over (η (s * A.whole))
      (η (boostSlice s A x)).host.id
      ((η s).obj.id * (b A).incl x) := by
  have f := flatBoost hs hx
  rw [f.host, eta_rhs hs hx.bundle]
  refine f.over f.fst.flatten_whole f.fst.over_id ?_
  rw [Slice.obj_mul, Ob.obj_whole, Ob.id_mul, Slice.whole_mul]
  exact (Ob.valid_whole _).over_id.mul (over_sub ..)

end


theorem Dancing.supDiag {ι : Type*} {U : Ultrafilter ι}
    {W : Coh} {G : QGroup} {Φ : CoreAction W G} [Φ.Basic]
    {A : ι → W.C.Ob} {x y} (h : Dancing Φ U A x) (k : Dancing Φ U A y) :
    Dancing Φ U A (fun z i => x z i ⊔ y z i) where
  code z := ((h.code z).and (k.code z)).mono fun _ a => a.1.sup a.2
  tr z := by
    filter_upwards [h.code 1, k.code 1, h.tr z, k.tr z] with i a b e e'
    rw [a.core.tr_sup b.core, e, e']

/-! ## The boost -/
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G} [Φ.Optimal]

variable [FreeUl U] [Pack.Theory.{u}]

@[expose] public def Slide.boost (s : Slide F L G) (p : Seed F L G) (Q : Pack F L) :
    Slide F L G where
  slice z i := boostSlice (s.slice z i) (Q.n i) (p.cut z i)
  link z := s.link z * p.link z
  host := (s.right Q).host
  clear := (s.right Q).clear
  shadow := (s.right Q).shadow

namespace Slide.Shows
variable {s : Slide F L G} {p : Seed F L G}
    {c d : ι → ℝ} {P Q : Pack F L} {B C : ZSeq G ι → D.C.Ob}
    (h : s.Shows Φ c P B) (k : p.Shows Φ d Q C)

include h k

open Endpt

omit [D.Here] [Φ.Optimal] [FreeUl U] [Pack.Theory.{u}] in
theorem aligned_boost (z : ZSeq G ι) :
    Align ((s.boost p Q).link z).g
      (fun i => F.g.slice ((s.boost p Q).interval z i))
      ((s.right Q).link z).g
      (fun i => F.g.slice ((s.right Q).interval z i)) := by
  let f i := ((s.link z).g.src i).id * F.g.arr (p.incl Q z i)
  refine Under.align (.of_over_lo (f := f) ?_ ?_ ?_)
  · filter_upwards [h.sat z, k.dancing.code z, (h.align z).src.eq] with i a b e
    have t := (overBoost a b.reg).map F.g
    change (s.link z).g.src i = F.g.ob ((W.η.slice (s.slice z i)).obj) at e
    rw [F.g.arr_id (by wt), F.g.arr_mul (by wt) (by wt) (by wt) (by wt),
      F.g.arr_id (by wt), ← e] at t
    exact t
  · filter_upwards [h.sat z, k.dancing.code z] with i a b
    change (F.g.slice (W.η.slice (boostSlice _ _ _))).lo =
      (F.g.slice (W.η.slice (_ * _))).lo
    rw [(satBoost a b.reg).eta.lo_map F.g,
      (a.mul b.reg.bundle.whole).eta.lo_map F.g, loBoost a b.reg, lo_rhs a b.reg.bundle]
  · have e : (p.link z).g.tgt = Q.base := by
      rw [← (p.link z).eta_tgt, k.tgt, k.eta]
    change ((s.link z).g * (p.link z).g).Arr ((s.link z).g * Q.g) f
      ((s.link z).g.tgt * (p.link z).g.tgt).id
    rw [Ob.id_mul, e]
    exact (Map.UPLink.Arr.id _).mul (k.arr z)

public theorem boost :
    (s.boost p Q).Shows Φ (c+d) (P*Q) (B*C) := by
  have r := h.right k.nl
  have full : Dancing Φ U Q.n (fun _ i => (W.η.ob (Q.n i)).full) :=
    .viaClear (Q.termNeutral.mono fun _ a => a.clear_full)
  refine {
    toPlaced := h.toPlaced.mulDiag k.toPlaced
    shadow_nl := r.shadow_nl
    shadow_same := r.shadow_same
    clear_host := r.clear_host
    clear_sat := r.clear_sat
    clear_obj := r.clear_obj
    clear_lo := r.clear_lo
    clear_hi := r.clear_hi
    host := r.host
    sat := fun z => ((h.sat z).and (k.dancing.code z)).mono fun _ a =>
      satBoost a.1 a.2.reg
    lo := (h.lo.mul full).changeCut fun z =>
      ((h.sat z).and (k.dancing.code z)).mono fun _ a => (loBoost a.1 a.2.reg).symm
    hi := ((h.hi.mul k.dancing).supDiag (h.lo.mul full)).changeCut fun z =>
      ((h.sat z).and (k.dancing.code z)).mono fun _ a => (hiBoost a.1 a.2.reg).symm
    src := ?_
    tgt := fun z => congrArg₂ (· * ·) (h.tgt z) (k.tgt z)
    align := fun z => (h.aligned_boost k z).trans (r.align z) }
  intro z
  filter_upwards [h.src z, k.src z] with i hi ki
  change (s.link z).src i * (p.link z).src i = F.c.ob _
  rw [hi, ki, ← F.c.ob_mul (by wt) (by wt)]
  unfold Slide.terms Seed.terms rotated
  rw [Place.shift_mul_shift, ← mul_add]
  rfl

end Slide.Shows
end
end Diag

end OAI.NumberTheory.BSD.RADCOM
