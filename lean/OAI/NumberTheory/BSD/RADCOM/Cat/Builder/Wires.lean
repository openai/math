module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-!
# Generating wires

A wire basis is a wide additive subcategory. Equipping every object with
its cuts and PP query operations for wires **determines the whole sheet**
(up to concrete elements). Accordingly it suffices to define an exact
functor on wires, together with its cut action.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet

/-- A wide additive subcategory. -/
structure Wires (C : Sheet) where
  Has : C.Arr → Prop
  id (X : C.Ob) : Has X.id
  zero (X Y : C.Ob) : Has (X.zero Y)
  neg {f} : Has f → Has (-f)
  add {f g : C.Arr} : f.Par g → Has f → Has g → Has (f + g)
  comp {g f : C.Arr} : f.tgt = g.src → Has g → Has f → Has (g ⊚ f)
  inl (X Y : C.Ob) : Has (X.inl Y)
  inr (X Y : C.Ob) : Has (X.inr Y)
  fst (X Y : C.Ob) : Has (X.fst Y)
  snd (X Y : C.Ob) : Has (X.snd Y)

namespace Wires
variable {C D : Sheet} (w : Wires C)

/-- Exactness laws on wires. Cut action only needed on single-host cuts. -/
structure Laws (ob : C.Ob → D.Ob) (arr : C.Arr → D.Arr)
    (cut : C.Ob → C.Cut → D.Cut) : Prop where
  arr_on {f} : w.Has f → arr f :ₒ ob f.src ⟶ ob f.tgt
  arr_id (X : C.Ob) : arr X.id = (ob X).id
  arr_add {f g : C.Arr} : f.Par g → w.Has f → w.Has g → arr (f + g) = arr f + arr g
  arr_comp {g f : C.Arr} :
    f.tgt = g.src → w.Has g → w.Has f → arr (g ⊚ f) = arr g ⊚ arr f
  cut_bot (X) : cut X ⊥ = ⊥
  cut_full (X) : cut X X.full = (ob X).full
  cut_inf {X : C.Ob} {U V} :
    U ≤ X.full → V ≤ X.full → cut X (U ⊓ V) = cut X U ⊓ cut X V
  cut_map {f U} : w.Has f → U ≤ f.src.full →
    cut f.tgt (f.map U) = (arr f).map (cut f.src U)
  cut_comap {f U} : w.Has f → U ≤ f.tgt.full →
    cut f.src (f.comap U) = (arr f).comap (cut f.tgt U)

/-- Action packaging. -/
structure Action (D : Sheet) where
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  cut : C.Ob → C.Cut → D.Cut
  laws : w.Laws ob arr cut

/-- An extension to a total PP map (also require `F.Total`). -/
structure Action.Extends {w} (a : Action w D) (F : C.Map D) [F.PP] : Prop where
  ob (X) : F.ob X = a.ob X
  arr {f} : w.Has f → F.arr f = a.arr f
  cut {X : C.Ob} {U} : U ≤ X.full → F.cut U = a.cut X U

def all (C : Sheet) : Wires C where
  Has _ := True
  id _ := trivial
  zero _ _ := trivial
  neg _ := trivial
  add _ _ _ := trivial
  comp _ _ _ := trivial
  inl _ _ := trivial
  inr _ _ := trivial
  fst _ _ := trivial
  snd _ _ := trivial

end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
