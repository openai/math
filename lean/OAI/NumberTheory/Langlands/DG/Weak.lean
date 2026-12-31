module

public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict
public import OAI.NumberTheory.Langlands.DG.Chain.Homology

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

def Chain.QuasiIso {A B : Ch} (f : Chain A B) : Prop :=
  ∀ n, Function.Bijective (f.homology n)

namespace Strict

variable {C : DGCat.{u}} {D : DGCat.{v}}

/-- Quasi-fully-faithful. -/
def QFF (F : Strict C D) : Prop :=
  ∀ X Y, (@F.map X Y).QuasiIso

/-- Quasi-equivalence. -/
def QEquiv (F : Strict C D) : Prop :=
  F.QFF ∧ F.h.EssSurj

theorem arr_eq (F : Strict C D) {X Y : C.Obj} (x : X ⟶ Y) :
    F.map.arr x = F.h.map x := by
  obtain ⟨x,rfl⟩ := C.π_surjective x
  rfl

theorem QFF.bijective {F : Strict C D} (h : F.QFF) (X Y) :
    Function.Bijective (F.h.map (X := X) (Y := Y)) := by
  have e : F.h.map (X := X) (Y := Y) = F.map.arr := funext (fun x => (F.arr_eq x).symm)
  rw [e]
  exact h X Y 0

theorem QFF.full {F : Strict C D} (h : F.QFF) : F.h.Full where
  map_surjective := (h.bijective _ _).surjective

theorem QFF.faithful {F : Strict C D} (h : F.QFF) : F.h.Faithful where
  map_injective e := (h.bijective _ _).injective e

theorem QEquiv.isEquivalence {F : Strict C D} (h : F.QEquiv) :
    F.h.IsEquivalence where
  full := h.1.full
  faithful := h.1.faithful
  essSurj := h.2

/-- DG fibration: surjective on hom complexes, with lifting of
homotopy equivalences. The latter is stated on cycles to ease
construction of pullback squares. -/
structure Fib (F : Strict C D) : Prop where
  surj (X Y) : Function.Surjective (@F.map X Y)
  lift {X Y} (a : D.Z (F.obj X) Y) (h : IsIso (D.π a)) :
    ∃ (Y' : C.Obj) (b : C.Z X Y'), IsIso (C.π b) ∧ F.obj Y' = Y ∧ F.zmap b ≍ a

def TrivFib (F : Strict C D) : Prop := F.Fib ∧ F.QEquiv

theorem Fib.lift_h {F : Strict C D} (h : F.Fib) {X Y}
    (a : F.obj X ⟶ Y) (ha : IsIso a) :
    ∃ (Y' : C.Obj) (b : X ⟶ Y'), IsIso b ∧ F.obj Y' = Y ∧ F.h.map b ≍ a := by
  obtain ⟨a,rfl⟩ := D.π_surjective a
  obtain ⟨Y',b,hb,rfl,e⟩ := h.lift a ha
  cases eq_of_heq e
  exact ⟨Y',C.π b,hb,rfl,heq_of_eq (F.h_map_π b)⟩

theorem TrivFib.obj_surjective {F : Strict C D} (h : F.TrivFib) :
    Function.Surjective F.obj := by
  intro Y
  have := h.2.2
  let e := F.h.objObjPreimageIso Y
  obtain ⟨X,_,_,eq,_⟩ := h.1.lift_h e.hom (by infer_instance)
  exact ⟨X,eq⟩

end Strict
end OAI.NumberTheory.Langlands.DG
