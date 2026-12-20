module
import Mathlib.Algebra.Group.Ext
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.RectTemplate

/-!
# Rectangles in regular sheets

* Constructor `regRectangle` for RightExact tensor. More generally,
  rectangle data in a regular sheet exist iff epis tensor to epis,
  and are unique.
* Flat-cylinder meet and preimage formulas; biexactness implies flat
  rectangles; in the abelian case this implies pure rectangles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Arr Ob Cut

variable {C : Sheet} [C.Tensor]
  {f g : C.Arr} {X Y : C.Ob} {U V W : C.Cut}

namespace Reg

variable [C.Reg]

def product (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  (X.incl U * Y.incl V).im

variable (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi)
include e

theorem product_im (hf : f.tgt = X) (hg : g.tgt = Y) :
    product X Y f.im g.im = (f*g).im := by
  obtain ⟨u,t,a,c⟩ :=
    (mono_incl X f.im).exists_epi_over (f := f) (by wt) (im_incl (by wt)).symm
  obtain ⟨v,s,b,d⟩ :=
    (mono_incl Y g.im).exists_epi_over (f := g) (by wt) (im_incl (by wt)).symm
  conv => rhs; rw [← c, ← d]
  rwₒ [comp_mul_comp, (e _ _ a b).im_comp]
  rfl

omit [C.Tensor] e in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Cut.exists_im (hu : U ≤ X.full) :
    ∃ f : C.Arr, f.tgt = X ∧ f.im = U :=
  ⟨_,tgt_incl X U,im_incl hu⟩

def template : C.RectTemplate where
  op := product
  unit {X U} hu := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    rwₒ [← im_id, product_im e, id_one, mul_one]
  assoc {X Y Z U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    rwₒ [product_im e, product_im e, product_im e, product_im e, mul_assoc]
  full X Y := by
    rwₒ [← im_id X, ← im_id Y, product_im e, ← id_mul, im_id]
  sup {X Y U V W} hu hv hw := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    obtain ⟨h,th,rfl⟩ := exists_im hw
    rwₒ [← im_copair, product_im e, product_im e, product_im e, im_copair_mul]

  map {f g U V} hu hv := by
    obtain ⟨u,tu,rfl⟩ := exists_im hu
    obtain ⟨v,tv,rfl⟩ := exists_im hv
    rwₒ [product_im e, ← im_comp, ← im_comp, ← im_comp, product_im e, comp_mul_comp]
  swap {X Y U V} hu hv := by
    obtain ⟨f,tf,rfl⟩ := exists_im hu
    obtain ⟨g,tg,rfl⟩ := exists_im hv
    rwₒ [product_im e, ← im_comp, swap_nat_of_tgt, product_im e, (epi_swap ..).im_comp]

end Reg

/-- Canonical rectangles in a regular sheet if tensors of epis are epic. -/
@[instance_reducible]
def regRectangleOfEpi [C.Reg]
    (e : ∀ f g : C.Arr, f.Epi → g.Epi → (f*g).Epi) : C.Rectangle :=
  (Reg.template e).rectangle

/-- Canonical rectangle data for right exact tensor. Not a global instance. -/
@[instance_reducible]
def regRectangle (C : Sheet) [C.Tensor] [C.RightExact] [C.Reg] : C.Rectangle :=
  regRectangleOfEpi fun _ _ => Epi.mul

namespace Rectangle

/-- Product for a specified rectangle structure. -/
def mul (r : C.Rectangle) (U V : C.Cut) : C.Cut :=
  let := r
  U * V

theorem ext (r s : C.Rectangle)
    (h : ∀ (X Y : C.Ob) (U V : C.Cut), U ≤ X.full → V ≤ Y.full →
      r.mul U V = s.mul U V) : r = s := by
  suffices hc : @Rectangle.cutMonoid _ _ r = @Rectangle.cutMonoid _ _ s by
    cases r; cases s; cases hc; rfl
  apply Monoid.ext
  funext U V
  induction U using induction_sup with
  | sup A B ih ik =>
    exact (@Rectangle.sup_mul _ _ r A B V).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
      (@Rectangle.sup_mul _ _ s A B V).symm)
  | single X U hu =>
    induction V using induction_sup with
    | sup A B ih ik =>
      exact (@Rectangle.mul_sup _ _ r U A B).trans ((congrArg₂ (· ⊔ ·) ih ik).trans
        (@Rectangle.mul_sup _ _ s U A B).symm)
    | single Y V hv => exact h _ _ _ _ hu hv

instance [C.Reg] : Subsingleton C.Rectangle where
  allEq r s := by
    apply ext
    intro X Y U V hu hv
    obtain ⟨f,_,rfl⟩ := exists_im hu
    obtain ⟨g,_,rfl⟩ := exists_im hv
    exact (@im_mul _ _ r f g).symm.trans (@im_mul _ _ s f g)

end Rectangle

omit [C.Tensor] in
theorem Arr.comap_im_via_ker (t : f.tgt = g.tgt) :
    f.comap g.im = (f.src.fst g.src).map (f.copair g).ker := by
  ext x
  rw [mem_comap, mem_map]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨y,_,e⟩ := mem_im.mp hy
    refine ⟨f.src.zip g.src x (-y), mem_ker.mpr ⟨zip_mem .., ?_⟩, ?_⟩
    · rw [copair_zip rfl rfl t, map_neg, e, add_neg_cancel]
    · rw [fst_zip, id_apply hx]
  · rintro ⟨z,hz,rfl⟩
    refine ⟨fst_mem .., ?_⟩
    obtain ⟨_,e⟩ := mem_ker.mp hz
    rw [copair_apply t, add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact neg_mem _ (apply_mem_im ..)

variable [C.Reg] [C.Rectangle]

theorem Ob.Flat.ker_mul_id (s : Y.Flat) (f : C.Arr) :
    (f * Y.id).ker = f.ker * Y.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by wt)⟩
  rw [← (s p).eq, im_mul, p.eq, im_id]

theorem Ob.Flat.ker_id_mul (s : Y.Flat) (f : C.Arr) :
    (Y.id * f).ker = Y.full * f.ker := by
  rw [← swap_map_ker_mul, s.ker_mul_id, src_id]
  rwₒ [map_swap_mul]

namespace Ob.Flat

theorem comap_mul_id (s : Y.Flat) (hu : U ≤ f.tgt.full) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  obtain ⟨g,t,rfl⟩ := exists_im hu
  have h : g.im * Y.full = (g * Y.id).im := by rw [im_mul, im_id]
  rwₒ [h, comap_im_via_ker t.symm, ← map_mul_id _ le_rfl, ← s.ker_mul_id,
       copair_mul rfl rfl (src_id _) t.symm, ← fst_plusMul, map_comp,
       ker_comp, (epi_plusMul ..).map_comap, comap_im_via_ker]
  rw [src_mul, src_mul, src_id]

theorem comap_id_mul (s : X.Flat) (hu : U ≤ f.tgt.full) :
    (X.id * f).comap (X.full * U) = X.full * f.comap U := by
  have h := swap_map_comap_mul f X.id (U * X.full)
  rw [s.comap_mul_id hu, src_id, tgt_id, map_swap_mul (by wt) le_rfl,
      map_swap_mul hu le_rfl] at h
  exact h.symm

theorem inf_mul_full (s : Y.Flat) (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V) * Y.full = U * Y.full ⊓ V * Y.full := by
  obtain ⟨f,t,rfl⟩ := exists_im hu
  rwₒ [← map_comap, ← map_mul_id _ le_rfl, ← s.comap_mul_id, map_comap, im_mul, im_id]

theorem full_mul_inf (s : X.Flat) (hu : U ≤ Y.full) (hv : V ≤ Y.full) :
    X.full * (U ⊓ V) = X.full * U ⊓ X.full * V := by
  rw [← map_swap_mul (inf_le_left.trans hu) le_rfl, s.inf_mul_full hu hv,
      (mono_swap ..).map_inf, map_swap_mul hu le_rfl, map_swap_mul hv le_rfl]

end Ob.Flat

omit [C.Reg] in
theorem Arr.map_id_mul_full (g : C.Arr) (hu : U ≤ X.full) :
    (X.id * g).map (U * g.src.full) = U * g.im := by
  rw [map_id_mul hu le_rfl, map_full rfl]

omit [C.Reg] in
theorem Arr.map_mul_id_full (f : C.Arr) (hv : V ≤ Y.full) :
    (f * Y.id).map (f.src.full * V) = f.im * V := by
  rw [map_mul_id le_rfl hv, map_full rfl]

theorem Arr.inf_mul_im (s : g.src.Flat) (m : (X.id * g).Mono)
    (hu : U ≤ X.full) (hv : V ≤ X.full) :
    (U ⊓ V)*g.im = U*g.im ⊓ V*g.im := by
  rw [← map_id_mul_full g (inf_le_left.trans hu),
      s.inf_mul_full hu hv, m.map_inf, map_id_mul_full g hu, map_id_mul_full g hv]

theorem Arr.comap_mul_im (s : g.src.Flat) (m : (f.tgt.id * g).Mono)
    (hu : U ≤ f.tgt.full) :
    f.comap U * g.im =
      f.src.full * g.im ⊓ (f * g.tgt.id).comap (U * g.im) := by
  have h : f.src.full * g.im = (f.src.id * g).im := by rw [im_mul, im_id]
  rwₒ [h, ← map_comap, ← comap_comp, cylinder_comm, comap_comp,
       ← map_id_mul_full g hu, m.comap_map, s.comap_mul_id, map_id_mul_full]

instance [C.Biexact] : C.FlatRects where
  inf_mul {X Y U V W} hu hv hw := by
    rw [← im_incl hw]
    exact inf_mul_im (by wt) (by wt) hu hv
  comap_mul {f Y U V} hu hv := by
    rw [← im_incl hv, comap_mul_im (by wt) (by wt) hu, tgt_incl]

omit [C.Reg] in
theorem pureRects_of_coker [C.Coker] [C.FlatRects] : C.PureRects where
  exchange {X Y U V} hu hv := by
    have h := comap_mul_cut (f := X.proj U) bot_le hv
    rw [comap_bot, bot_mul_cut, comap_bot, ker_mul_id, ker_proj hu, src_proj] at h
    exact (inf_comm ..).trans h.symm

instance [C.Biexact] [C.Coker] : C.PureRects := pureRects_of_coker

omit [C.Reg] in
theorem Arr.ker_mul_le (f g : C.Arr) :
    f.ker * g.src.full ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g ⊥ g.tgt.full
  rwa [comap_full rfl, bot_mul_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem Arr.mul_ker_le (f g : C.Arr) :
    f.src.full * g.ker ≤ (f*g).ker := by
  have h := mul_le_comap_mul f g f.tgt.full ⊥
  rwa [comap_full rfl, mul_bot_cut, comap_bot, comap_bot] at h

omit [C.Reg] in
theorem rightExact_of_ker_mul_id
    (h : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).ker ≤ g.ker * X.full) :
    C.RightExact where
  epi X _ e := e.mul_of_rectangle X.epi_id
  exact X f g p e := by
    refine ⟨by simp [p.mid], ?_⟩
    rw [im_mul, p.eq, im_id]
    exact le_antisymm (ker_mul_le g X.id) (h g e X)

omit [C.Reg] in
theorem Ob.flat_of_ker_mul_id
    (h : ∀ g : C.Arr, (g * X.id).ker ≤ g.ker * X.full) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], ?_⟩
  rw [im_mul, p.eq, im_id]
  exact le_antisymm (ker_mul_le g X.id) (h g)

theorem Arr.Epi.ker_mul_id [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (f * X.id).ker = f.ker * X.full := by
  have p : Exact (f.src.incl f.ker) f := ⟨tgt_incl .., im_incl (by wt)⟩
  rw [← (p.mul_id_of_epi e X).eq, im_mul, p.eq, im_id]

theorem Arr.Epi.ker_id_mul [C.RightExact] (e : f.Epi) (X : C.Ob) :
    (X.id * f).ker = X.full * f.ker := by
  rw [← swap_map_ker_mul, e.ker_mul_id, src_id]
  rwₒ [map_swap_mul]

namespace Arr.Epi

variable [C.RightExact]

theorem comap_mul_id_mul (e : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (U*V) = f.ker * Y.full ⊔ f.comap U * V := by
  have h : U*V = (f * Y.id).map (f.comap U * V) := by
    rwₒ [map_mul_id, e.map_comap]
  rwₒ [h, comap_map, e.ker_mul_id, inf_of_le_left]

theorem comap_id_mul_mul (e : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (U*V) = X.full * g.ker ⊔ U * g.comap V := by
  have h : U*V = (X.id * g).map (U * g.comap V) := by
    rwₒ [map_id_mul, e.map_comap]
  rwₒ [h, comap_map, e.ker_id_mul, inf_of_le_left]

theorem comap_mul_id (e : f.Epi) (hu : U ≤ f.tgt.full) (Y : C.Ob) :
    (f * Y.id).comap (U * Y.full) = f.comap U * Y.full := by
  rw [e.comap_mul_id_mul hu le_rfl,
      sup_of_le_right (mul_le_mul_left (ker_le_comap ..) _)]

theorem comap_id_mul (e : g.Epi) (X : C.Ob) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.full * V) = X.full * g.comap V := by
  rw [e.comap_id_mul_mul le_rfl hv,
      sup_of_le_right (mul_le_mul_right (ker_le_comap ..) _)]

end Arr.Epi

end OAI.NumberTheory.BSD.RADCOM.Sheet
