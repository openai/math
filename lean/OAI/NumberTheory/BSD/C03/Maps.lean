module

public import OAI.NumberTheory.BSD.C03.Core

/-!
# Maps of bundles

Arrows record the arrow on objects and the induced arrow on fibers.
They can be constructed from just the former.
The record allows specifying either presentation or both so that
both arithmetic and generic formulas for composite operations can be
used without casts.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC}

/-- Degree-zero cut in a neutral bundle. -/
def Clear (B : A.Bundle) (X : B.Cut) : Prop := B.Neutral ∧ B.deg X = 0

structure Hom (B D : A.Bundle) where
  obj : B.obj ⟶ₒ D.obj
  fiber : B.fiber ⟶ₒ D.fiber
  comm : B.link.relHom D.link obj fiber

structure Iso (B D : A.Bundle) where
  obj : B.obj ≅ₒ D.obj
  fiber : B.fiber ≅ₒ D.fiber
  comm : B.link.relIso D.link obj fiber

infixr:25 " ⟶ᵦ " => BSD.AC.Bundle.Hom
infixr:25 " ≅ᵦ " => BSD.AC.Bundle.Iso

section gen

variable (B D E : A.Bundle)

@[simp] theorem vol_obj : B.obj.vol = B.rank :=
  (A.vol_η _).symm.trans B.fiberIso.vol_eq

theorem rank_nonneg : 0 ≤ B.rank := B.fiber.vol_nonneg

theorem gen_apply (f : B.obj ⟶ₒ D.obj) (x : B.fiber) :
    B.gen D f x = D.fiberIso (A.η.map f (B.fiberIso.symm x)) := rfl

@[simp] theorem gen_id : B.gen B B.obj.id = B.fiber.id := by
  ext x
  rw [gen_apply, A.η.map_id, Obj.id_apply, Obj.id_apply, B.fiberIso.apply_symm_apply]

theorem gen_comp (g : D.obj ⟶ₒ E.obj) (f : B.obj ⟶ₒ D.obj) :
    B.gen E (g.comp f) = (D.gen E g).comp (B.gen D f) := by
  ext x
  rw [gen_apply, A.η.map_comp, Obj.Hom.comp_apply, Obj.Hom.comp_apply,
    gen_apply, gen_apply, D.fiberIso.symm_apply_apply]

@[simp] theorem gen_add (f g : B.obj ⟶ₒ D.obj) :
    B.gen D (f + g) = B.gen D f + B.gen D g := by
  ext x
  rw [gen_apply, A.η.map_add, Obj.Hom.add_apply, Obj.Hom.add_apply,
    map_add, gen_apply, gen_apply]

@[simp] theorem gen_zero : B.gen D 0 = 0 := by
  apply add_left_cancel (a := B.gen D 0)
  rw [← gen_add, add_zero, add_zero]

def genAdd : (B.obj ⟶ₒ D.obj) →+ (B.fiber ⟶ₒ D.fiber) where
  toFun := B.gen D
  map_zero' := B.gen_zero D
  map_add' := B.gen_add D

@[simp] theorem gen_neg (f : B.obj ⟶ₒ D.obj) :
    B.gen D (-f) = -B.gen D f := map_neg (B.genAdd D) f

@[simp] theorem gen_sub (f g : B.obj ⟶ₒ D.obj) :
    B.gen D (f - g) = B.gen D f - B.gen D g := map_sub (B.genAdd D) f g

@[simp] theorem gen_iso_inv (e : B.obj ≅ₒ D.obj) (x : D.fiber) :
    B.gen D e.hom (D.gen B e.symm.hom x) = x := by
  have h : e.hom.comp e.symm.hom = D.obj.id := Obj.Hom.ext e.apply_symm_apply
  rw [← Obj.Hom.comp_apply, ← gen_comp, h, gen_id]
  rfl

@[simp] theorem gen_inv_iso (e : B.obj ≅ₒ D.obj) (x : B.fiber) :
    D.gen B e.symm.hom (B.gen D e.hom x) = x := by
  have h : e.symm.hom.comp e.hom = B.obj.id := Obj.Hom.ext e.symm_apply_apply
  rw [← Obj.Hom.comp_apply, ← gen_comp, h, gen_id]
  rfl

def genIso (e : B.obj ≅ₒ D.obj) : B.fiber ≅ₒ D.fiber :=
  ⟨B.gen D e.hom,
   bijective_iff_has_inverse.mpr
     ⟨_, B.gen_inv_iso D e, B.gen_iso_inv D e⟩⟩

@[simp] theorem genIso_hom (e : B.obj ≅ₒ D.obj) :
    (B.genIso D e).hom = B.gen D e.hom := rfl

def id : B ⟶ᵦ B := ⟨B.obj.id, B.fiber.id, B.gen_id⟩

def ofObj (f : B.obj ⟶ₒ D.obj) : B ⟶ᵦ D :=
  ⟨f, B.gen D f, rfl⟩

def ofIso (e : B.obj ≅ₒ D.obj) : B ≅ᵦ D :=
  ⟨e, B.genIso D e, rfl⟩

@[simp] theorem id_obj : B.id.obj = B.obj.id := rfl
@[simp] theorem id_fiber : B.id.fiber = B.fiber.id := rfl

@[simp] theorem ofObj_obj (f : B.obj ⟶ₒ D.obj) :
    (B.ofObj D f).obj = f := rfl
@[simp] theorem ofObj_fiber (f : B.obj ⟶ₒ D.obj) :
    (B.ofObj D f).fiber = B.gen D f := rfl
@[simp] theorem ofIso_obj (e : B.obj ≅ₒ D.obj) :
    (B.ofIso D e).obj = e := rfl
@[simp] theorem ofIso_fiber (e : B.obj ≅ₒ D.obj) :
    (B.ofIso D e).fiber = B.genIso D e := rfl

end gen

variable {B D E K : A.Bundle}

namespace Hom

@[simp] theorem gen_obj (f : B ⟶ᵦ D) : B.gen D f.obj = f.fiber := f.comm

@[ext] theorem ext {f g : B ⟶ᵦ D} (h : f.obj = g.obj) : f = g := by
  have h' : f.fiber = g.fiber := by rw [← gen_obj, ← gen_obj, h]
  cases f; cases g; cases h; cases h'; rfl

theorem integral (f : B ⟶ᵦ D) : B.Integral D f.fiber := ⟨_, f.gen_obj⟩

def comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) : B ⟶ᵦ E where
  obj := g.obj.comp f.obj
  fiber := g.fiber.comp f.fiber
  comm := by
    change B.gen E (g.obj.comp f.obj) = _
    rw [gen_comp B D E, gen_obj, gen_obj]

infixr:70 " ∘ᵦ " => BSD.AC.Bundle.Hom.comp

instance : Zero (B ⟶ᵦ D) := ⟨⟨0, 0, B.gen_zero D⟩⟩
instance : Add (B ⟶ᵦ D) := ⟨fun f g =>
  ⟨f.obj + g.obj, f.fiber + g.fiber, by
    change B.gen D (f.obj + g.obj) = _
    rw [gen_add, gen_obj, gen_obj]⟩⟩
instance : Neg (B ⟶ᵦ D) := ⟨fun f =>
  ⟨-f.obj, -f.fiber, by
    change B.gen D (-f.obj) = _
    rw [gen_neg, gen_obj]⟩⟩
instance : Sub (B ⟶ᵦ D) := ⟨fun f g =>
  ⟨f.obj - g.obj, f.fiber - g.fiber, by
    change B.gen D (f.obj - g.obj) = _
    rw [gen_sub, gen_obj, gen_obj]⟩⟩

@[simp] theorem comp_obj (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (g ∘ᵦ f).obj = g.obj.comp f.obj := rfl
@[simp] theorem comp_fiber (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (g ∘ᵦ f).fiber = g.fiber.comp f.fiber := rfl
@[simp] theorem zero_obj :
    (0 : B ⟶ᵦ D).obj = 0 := rfl
@[simp] theorem zero_fiber :
    (0 : B ⟶ᵦ D).fiber = 0 := rfl
@[simp] theorem add_obj (f g : B ⟶ᵦ D) :
    (f + g).obj = f.obj + g.obj := rfl
@[simp] theorem add_fiber (f g : B ⟶ᵦ D) :
    (f + g).fiber = f.fiber + g.fiber := rfl
@[simp] theorem neg_obj (f : B ⟶ᵦ D) :
    (-f).obj = -f.obj := rfl
@[simp] theorem neg_fiber (f : B ⟶ᵦ D) :
    (-f).fiber = -f.fiber := rfl
@[simp] theorem sub_obj (f g : B ⟶ᵦ D) :
    (f - g).obj = f.obj - g.obj := rfl
@[simp] theorem sub_fiber (f g : B ⟶ᵦ D) :
    (f - g).fiber = f.fiber - g.fiber := rfl

instance : AddCommGroup (B ⟶ᵦ D) where
  add_assoc f g h := ext (add_assoc f.obj g.obj h.obj)
  zero_add f := ext (zero_add f.obj)
  add_zero f := ext (add_zero f.obj)
  add_comm f g := ext (add_comm f.obj g.obj)
  neg_add_cancel f := ext (neg_add_cancel f.obj)
  sub_eq_add_neg f g := ext (sub_eq_add_neg f.obj g.obj)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_obj {ι : Type*} (s : Finset ι) (f : ι → B ⟶ᵦ D) :
    (∑ i ∈ s, f i).obj = ∑ i ∈ s, (f i).obj :=
  map_sum (⟨⟨obj, rfl⟩, fun _ _ => rfl⟩ : (B ⟶ᵦ D) →+ _) _ _

@[simp] theorem sum_fiber {ι : Type*} (s : Finset ι) (f : ι → B ⟶ᵦ D) :
    (∑ i ∈ s, f i).fiber = ∑ i ∈ s, (f i).fiber :=
  map_sum (⟨⟨fiber, rfl⟩, fun _ _ => rfl⟩ : (B ⟶ᵦ D) →+ _) _ _

@[simp] theorem comp_id (f : B ⟶ᵦ D) : f ∘ᵦ B.id = f := ext (by ext; rfl)
@[simp] theorem id_comp (f : B ⟶ᵦ D) : D.id ∘ᵦ f = f := ext (by ext; rfl)

theorem comp_assoc (h : E ⟶ᵦ K) (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (h ∘ᵦ g) ∘ᵦ f = h ∘ᵦ g ∘ᵦ f := rfl

end Hom

namespace Iso

def hom (e : B ≅ᵦ D) : B ⟶ᵦ D :=
  ⟨e.obj.hom, e.fiber.hom, e.comm⟩

@[simp] theorem hom_obj (e : B ≅ᵦ D) : e.hom.obj = e.obj.hom := rfl
@[simp] theorem hom_fiber (e : B ≅ᵦ D) : e.hom.fiber = e.fiber.hom := rfl

@[simp] theorem gen_obj (e : B ≅ᵦ D) :
    B.gen D e.obj.hom = e.fiber.hom := e.comm

@[simp] theorem genIso_obj (e : B ≅ᵦ D) :
    B.genIso D e.obj = e.fiber :=
  Obj.Iso.ext (fun x => DFunLike.congr_fun e.gen_obj x)

@[ext] theorem ext {e f : B ≅ᵦ D} (h : e.obj = f.obj) : e = f := by
  have h' : e.fiber = f.fiber := by rw [← genIso_obj, ← genIso_obj, h]
  cases e; cases f; cases h; cases h'; rfl

def refl (B : A.Bundle) : B ≅ᵦ B :=
  ⟨.refl _, .refl _, B.gen_id⟩

def trans (e : B ≅ᵦ D) (f : D ≅ᵦ E) : B ≅ᵦ E :=
  ⟨e.obj.trans f.obj, e.fiber.trans f.fiber, (f.hom ∘ᵦ e.hom).comm⟩

def symm (e : B ≅ᵦ D) : D ≅ᵦ B where
  obj := e.obj.symm
  fiber := e.fiber.symm
  comm := by
    change D.gen B e.obj.symm.hom = e.fiber.symm.hom
    ext x
    apply e.fiber.injective
    change e.fiber.hom _ = e.fiber (e.fiber.symm x)
    rw [e.fiber.apply_symm_apply, ← e.gen_obj, gen_iso_inv]

@[simp] theorem refl_obj : (refl B).obj = .refl _ := rfl
@[simp] theorem trans_obj (e : B ≅ᵦ D) (f : D ≅ᵦ E) :
    (e.trans f).obj = e.obj.trans f.obj := rfl
@[simp] theorem symm_obj (e : B ≅ᵦ D) : e.symm.obj = e.obj.symm := rfl
@[simp] theorem refl_fiber : (refl B).fiber = .refl _ := rfl
@[simp] theorem trans_fiber (e : B ≅ᵦ D) (f : D ≅ᵦ E) :
    (e.trans f).fiber = e.fiber.trans f.fiber := rfl
@[simp] theorem symm_fiber (e : B ≅ᵦ D) : e.symm.fiber = e.fiber.symm := rfl

@[simp] theorem symm_hom_hom (e : B ≅ᵦ D) :
    e.symm.hom ∘ᵦ e.hom = B.id :=
  Hom.ext (Obj.Hom.ext e.obj.symm_apply_apply)

@[simp] theorem hom_symm_hom (e : B ≅ᵦ D) :
    e.hom ∘ᵦ e.symm.hom = D.id :=
  Hom.ext (Obj.Hom.ext e.obj.apply_symm_apply)

theorem mass_eq (e : B ≅ᵦ D) : B.mass = D.mass := A.degree_iso e.obj

theorem rank_eq (e : B ≅ᵦ D) : B.rank = D.rank := e.fiber.vol_eq

end Iso

namespace Integral

def lift {f} (hf : B.Integral D f) : B ⟶ᵦ D :=
  ⟨hf.choose, f, hf.choose_spec⟩

@[simp] theorem lift_fiber {f} (hf : B.Integral D f) : hf.lift.fiber = f := rfl

theorem id (B : A.Bundle) : B.Integral B B.fiber.id := B.id.integral

theorem comp {g f} (hg : D.Integral E g) (hf : B.Integral D f) :
    B.Integral E (g.comp f) := (hg.lift ∘ᵦ hf.lift).integral

theorem zero (B D : A.Bundle) : B.Integral D 0 := (0 : B ⟶ᵦ D).integral

theorem add {f g} (hf : B.Integral D f) (hg : B.Integral D g) :
    B.Integral D (f + g) := (hf.lift + hg.lift).integral

theorem neg {f} (hf : B.Integral D f) :
    B.Integral D (-f) := (-hf.lift).integral

theorem sub {f g} (hf : B.Integral D f) (hg : B.Integral D g) :
    B.Integral D (f - g) := (hf.lift - hg.lift).integral

end Integral

section Transport
variable (B : A.Bundle) {X : A.G.Obj} (e : B.fiber ≅ₒ X)

/-- Change generic fiber. -/
@[implicit_reducible] def transport (e : B.fiber ≅ₒ X) : A.Bundle where
  obj := B.obj
  fiber := X
  link := ⟨B.fiberIso.trans e⟩
  free := B.free

def transportIso : B ≅ᵦ B.transport e where
  obj := .refl _
  fiber := e
  comm := by
    change B.gen (B.transport e) B.obj.id = e.hom
    ext x
    rw [gen_apply, A.η.map_id, Obj.id_apply]
    exact congrArg e (B.fiberIso.apply_symm_apply x)

@[simp] theorem transportIso_obj : (B.transportIso e).obj = .refl _ := rfl
@[simp] theorem transportIso_fiber : (B.transportIso e).fiber = e := rfl
end Transport

end OAI.NumberTheory.BSD.AC.Bundle
