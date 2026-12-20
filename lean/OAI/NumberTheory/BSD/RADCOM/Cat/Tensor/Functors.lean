module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Tensoring as a functor

`X.tensorLeft` is tensoring by `X` on the left, similarly `X.tensorRight`.
PP structure when `X.FlatCylinder`: supplied if `[Fact X.Flat]` in
the regular case, or automatically with flat rectangles.
The cut actions are global products with `X.full`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr Cut

variable {C : Sheet} [C.Tensor]

def tensorLeft (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X*Y
  arr f := X.id * f
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := mul_add_arr _ p
  arr_comp' _ _ t _ _ _ := id_mul_comp _ t

def tensorRight (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := Y*X
  arr f := f * X.id
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := add_mul_arr p _
  arr_comp' _ _ t _ _ _ := comp_mul_id t _

instance (X : C.Ob) : X.tensorLeft.Total := ⟨fun _ => trivial⟩
instance (X : C.Ob) : X.tensorRight.Total := ⟨fun _ => trivial⟩

@[simp, wt] theorem tensorLeft_ob (X Y : C.Ob) : X.tensorLeft.ob Y = X*Y := rfl
@[simp, wt] theorem tensorRight_ob (X Y : C.Ob) : X.tensorRight.ob Y = Y*X := rfl
@[simp, wt] theorem tensorLeft_arr (X : C.Ob) (f : C.Arr) :
    X.tensorLeft.arr f = X.id * f := rfl
@[simp, wt] theorem tensorRight_arr (X : C.Ob) (f : C.Arr) :
    X.tensorRight.arr f = f * X.id := rfl

instance [C.Biexact] (X : C.Ob) : Fact X.Flat := ⟨X.flat⟩

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorLeft.MidExact where
  mid p _ _ _ := h.out.exact_id_mul p

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorRight.MidExact where
  mid p _ _ _ := h.out p

variable [C.Rectangle]

/-- Cylinder preserves intersections and preimages (both ways round). -/
class FlatCylinder (X : C.Ob) : Prop where
  inf_mul {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → (U ⊓ V)*X.full = U*X.full ⊓ V*X.full
  mul_inf {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → X.full*(U ⊓ V) = X.full*U ⊓ X.full*V
  comap_mul_id {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (f * X.id).comap (U*X.full) = f.comap U * X.full
  comap_id_mul {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (X.id * f).comap (X.full*U) = X.full * f.comap U

instance [C.FlatRects] (X : C.Ob) : X.FlatCylinder where
  inf_mul hu hv := inf_mul_cut hu hv le_rfl
  mul_inf hu hv := mul_inf_cut le_rfl hu hv
  comap_mul_id hu := Arr.comap_mul_id hu X
  comap_id_mul hu := Arr.comap_id_mul X hu

theorem Flat.flatCylinder [C.Reg] {X : C.Ob} (h : X.Flat) : X.FlatCylinder where
  inf_mul hu hv := h.inf_mul_full hu hv
  mul_inf hu hv := h.full_mul_inf hu hv
  comap_mul_id hu := h.comap_mul_id hu
  comap_id_mul hu := h.comap_id_mul hu

instance [C.Reg] (X : C.Ob) [h : Fact X.Flat] : X.FlatCylinder :=
  h.out.flatCylinder

instance (X : C.Ob) [X.FlatCylinder] : X.tensorLeft.PP where
  cut U := X.full * U
  bot := mul_bot_cut _
  sup := mul_sup_cut _
  full Y _ := (full_mul X Y).symm
  inf _ _ _ _ hu hv := FlatCylinder.mul_inf hu hv
  map _ _ _ _ hu := (map_id_mul le_rfl hu).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_id_mul hu).symm

instance (X : C.Ob) [X.FlatCylinder] : X.tensorRight.PP where
  cut U := U * X.full
  bot := bot_mul_cut _
  sup _ _ := sup_mul_cut ..
  full Y _ := (full_mul Y X).symm
  inf _ _ _ _ hu hv := FlatCylinder.inf_mul hu hv
  map _ _ _ _ hu := (map_mul_id hu le_rfl).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_mul_id hu).symm

@[simp, wt] theorem tensorLeft_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorLeft.cut U = X.full * U := rfl

@[simp, wt] theorem tensorRight_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorRight.cut U = U * X.full := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
