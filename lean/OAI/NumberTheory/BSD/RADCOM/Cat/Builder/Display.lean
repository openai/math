module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# Displaying seeds on sheets

Simultaneous action of wires and cuts. Not every display is faithful.
The model theorem yields an exact realization, bijective on objects
and cuts.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed

open Sheet

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

/-- Exact action of a seed on a sheet. Biproducts are automatically
preserved up to isomorphism. -/
structure Display (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : arr f :ₒ obj A ⟶ obj B
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = arr g ⊚ arr f
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)

namespace Display
variable {s : Seed P Cut} {C : Sheet} (F : Display s C)

structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = F.obj A ⊞ F.obj B
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

/-- The displayed elements witness even infinite intersections. -/
def Intersection : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ x ∈ (F.obj A).full, (∀ w ∈ S, x ∈ F.cut w) → x ∈ F.cut v

end Display

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
