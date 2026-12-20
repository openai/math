module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.ShapeFree
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TagLift
import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Reindex by a shape

Instantiate a projective shape S as the new label set on a Sheet D,
with strict equivalence P. Any shape on D becomes a shape on C over S.
A section given by projectivity thus gives a section of that shape on D;
this can be done with prescribed values on generators.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag] {ι : Type 1}

public structure HasGenerators (g : ι → C.Ob) : Prop where
  section_lift (S : C.Shape) (l : ι → S.Lab) : (∀ i, S.obj (l i) = g i) →
    ∃ f, S.IsSection f ∧ ∀ i, f (g i) = l i

public theorem HasGenerators.freeShape {g : ι → C.Ob} (h : HasGenerators g) :
    C.FreeShape where
  split S surj := by
    choose l hl using fun i => surj (g i)
    obtain ⟨f,hf,_⟩ := h.section_lift S l hl
    exact ⟨f,hf⟩

namespace Shape
variable (S : C.Shape)

def r : C.Relabel S.Lab where
  ob := S.obj
  zero := S.zero
  plus := S.plus
  split a b := (S.obj a ⊞ S.obj b).id
  full_zero := by rw [S.obj_zero, full_zero]
  on_split a b := by rw [S.obj_plus]; wt
  iso_split _ _ := by wt

def sd : S.r.F.SubData :=
  .ofStrict S.r.F S.sub (fun X u _ => S.obj_sub X u)

def qd : S.r.F.QuotData :=
  .ofStrict S.r.F S.quot (fun X u _ => S.obj_quot X u)

instance : S.r.sheet.Ab where
  toReg := S.sd.reg
  toCoker := S.qd.coker

instance [C.StrictZero] : S.r.sheet.StrictZero where
  eq_zero X h := by
    apply S.eq_zero
    apply Ob.full_eq_bot.mp
    change (S.r.F.ob X).full = ⊥
    rw [← S.r.F.cut_fullT, h, S.r.F.cut_bot]
  incl_full X := S.sd.incl_full X (S.sub_full X) (incl_full (S.r.F.ob X))
  proj_bot X := S.qd.proj_bot X (S.quot_bot X) (proj_bot (S.r.F.ob X))

local instance : Monoid S.r.sheet.Ob := S.monoid

def splits : Map.Splits S.r.F.Dom S.r.F.ob :=
  S.r.F.strictSplits S.obj_one S.obj_mul

instance : S.r.sheet.Tensor := S.splits.liftTensor

instance : S.r.F.Sym := S.splits.liftSym

def t : TagData S.obj S.r.F.split where
  tag := S.tag
  enter a r := (S.obj a).enter r
  enter_on _ _ := by rw [S.obj_tag]; wt
  enter_iso _ _ := by wt
  comm a b _ _ h := (S.commute_tag a b h).eq
  swap a b r s h := by
    change _ ⊚ (S.obj _ * S.obj _).id = (S.obj _ * S.obj _).id
    rwₒ [S.obj_tag, S.obj_tag, comp_id]
    have ap := tag_apart (S.obj a) (S.obj b) h
    rw [ap, ap.commute.eq]

instance : S.r.sheet.Tag := S.r.F.liftTag S.t

instance : S.r.F.Strict where
  toStrictAdd := S.r.strictAdd S.obj_zero (fun _ _ => rfl)
  toStrictSub := S.sd.strictSub (fun _ _ _ => rfl)
  toStrictQuot := S.qd.strictQuot (fun _ _ _ => rfl)
  toStrictMul := S.r.F.strictSplits_strictMul S.obj_one S.obj_mul
  enter X r _ := S.r.F.liftTag_enter S.t X r

variable (X : S.r.sheet.Ob) (u : C.Cut)

def back : S.r.sheet.Cut :=
  S.r.F.liftCut X (u ⊓ (S.obj X).full)

theorem cut_back : S.r.F.cut (S.back X u) = u ⊓ (S.obj X).full :=
  S.r.F.cut_liftCutT inf_le_right

theorem back_inf : S.back X (u ⊓ (S.obj X).full) = S.back X u := by
  rw [back, back, inf_assoc, inf_idem]

theorem back_le : S.back X u ≤ X.full := by unfold back; wt

theorem back_cut {v : S.r.sheet.Cut} (hv : v ≤ X.full) :
    S.back X (S.r.F.cut v) = v := by
  have h : _ ≤ (S.obj X).full := S.r.F.cut_le_fullT hv
  rw [back, inf_of_le_left h, S.r.F.liftCut_cutT hv]

theorem back_full : S.back X (S.obj X).full = X.full := by
  have := S.back_cut X le_rfl
  rw [S.r.F.cut_fullT] at this
  exact this

theorem back_bot : S.back X ⊥ = ⊥ := by
  have := S.back_cut X bot_le
  rwa [S.r.F.cut_bot] at this

theorem sub_back : X.sub (S.back X u) = S.sub X u :=
  (S.sd.sub_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.sub_inf X u)

theorem quot_back : X.quot (S.back X u) = S.quot X u :=
  (S.qd.quot_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.quot_inf X u)

variable (K : S.r.sheet.Shape)

def push : C.Shape where
  Lab := K.Lab
  obj a := S.obj (K.obj a)
  zero := K.zero
  plus := K.plus
  tag := K.tag
  sub a u := K.sub a (S.back (K.obj a) u)
  quot a u := K.quot a (S.back (K.obj a) u)
  obj_one := by rw [K.obj_one]; exact S.obj_one
  obj_mul _ _ := by rw [K.obj_mul]; exact S.obj_mul ..
  obj_zero := by rw [K.obj_zero]; exact S.obj_zero

  obj_plus _ _ := by rw [K.obj_plus]; exact S.obj_plus ..
  obj_tag _ _ := by rw [K.obj_tag]; exact S.obj_tag ..
  obj_sub _ _ := by rw [K.obj_sub, S.sub_back, S.obj_sub]
  obj_quot _ _ := by rw [K.obj_quot, S.quot_back, S.obj_quot]
  eq_zero a h := K.eq_zero a (S.eq_zero _ h)
  commute_tag a b _ _ h := K.commute_tag a b h
  sub_inf _ _ := by rw [S.back_inf]
  quot_inf _ _ := by rw [S.back_inf]
  sub_full _ := by rw [S.back_full, K.sub_full]
  quot_bot _ := by rw [S.back_bot, K.quot_bot]

theorem push_hom : (S.push K).IsHom S K.obj where
  obj _ := rfl
  one := K.obj_one
  mul := K.obj_mul
  zero := K.obj_zero
  plus := K.obj_plus
  tag := K.obj_tag
  sub _ _ := (K.obj_sub ..).trans (S.sub_back ..)
  quot _ _ := (K.obj_quot ..).trans (S.quot_back ..)

theorem section_of_push {f : S.r.sheet.Ob → K.Lab} (hf : S.IsHom (S.push K) f)
    (h : ∀ X, K.obj (f X) = X) : K.IsSection f where
  obj := h
  one := hf.one
  mul := hf.mul
  zero := hf.zero
  plus := hf.plus
  tag := hf.tag
  sub X v := by
    have e : f (S.sub X (S.r.F.cut (v ⊓ X.full))) =
      K.sub (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.sub ..
    rw [← S.sub_back, h, S.back_cut X inf_le_right, Ob.sub_inf] at e
    exact e.trans (by simpa only [h] using K.sub_inf (f X) v)
  quot X v := by
    have e : f (S.quot X (S.r.F.cut (v ⊓ X.full))) =
      K.quot (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.quot ..
    rw [← S.quot_back, h, S.back_cut X inf_le_right, Ob.quot_inf] at e
    exact e.trans (by simpa only [h] using K.quot_inf (f X) v)

theorem hasGenerators {gen : ι → S.r.sheet.Ob} (hp : S.Projective gen) :
    HasGenerators gen where
  section_lift L l hl := by
    obtain ⟨f,hf,h,g⟩ := hp.lift (S.push L) L.obj l (S.push_hom L) hl
    exact ⟨f, S.section_of_push L hf h, g⟩

end Shape

public theorem exists_free_generators [C.StrictZero] (g : ι → C.Ob) (hg : Function.Surjective g) :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag) (_ : A.StrictZero)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym) (_ : P.Strict) (_ : P.IsEquiv)
      (gen : ι → A.Ob),
      (∀ i, P.ob (gen i) = g i) ∧ HasGenerators gen := by
  obtain ⟨S, gen, ho, hp⟩ := Shape.exists_projective g
  have he : S.r.F.IsEquiv := by
    apply S.r.isEquiv_of_surjective
    intro X
    obtain ⟨i, rfl⟩ := hg X
    exact ⟨gen i, ho i⟩
  exact ⟨S.r.sheet, inferInstance, inferInstance, inferInstance, inferInstance, S.r.F,
    inferInstance, inferInstance, inferInstance, inferInstance, he, gen, ho, S.hasGenerators hp⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
