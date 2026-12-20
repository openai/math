module
public import OAI.NumberTheory.BSD.C03.MapsMore

/-!
# Diagrams of bundles

We use this especially in packaging restriction families, where a vertex is
a tape or a slot, and arrows are radices, restrictions and evaluations.
Bundles and arrows carry both coherent and generic parts. We use this
explicit diagram shape (vertices `I`, edges `E`) instead of full category
of paths; path-relations as needed are separate.

This file: basic API. `X ⟶ᴰ Y`, `X ≅ᴰ Y` are natural transformations, resp.
isomorphisms. `g ∘ᴰ f` for composition.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD
open AC

structure BDiag (A : AC) {I : Type} (E : I → I → Type) where
  obj : I → A.Bundle
  map {i j : I} : E i j → (obj i ⟶ᵦ obj j)

variable {A : AC} {I J : Type} {E : I → I → Type} {F : J → J → Type}

structure BDiag.Hom (X Y : BDiag A E) where
  app (i) : X.obj i ⟶ᵦ Y.obj i
  natural {i j} (e : E i j) : app j ∘ᵦ X.map e = Y.map e ∘ᵦ app i

structure BDiag.Iso (X Y : BDiag A E) where
  app (i) : X.obj i ≅ᵦ Y.obj i
  natural {i j} (e : E i j) : (app j).hom ∘ᵦ X.map e = Y.map e ∘ᵦ (app i).hom

scoped infixr:25 " ⟶ᴰ " => BDiag.Hom
scoped infixr:25 " ≅ᴰ " => BDiag.Iso

namespace BDiag

variable {W X Y Z : BDiag A E}

@[ext] theorem Hom.ext {f g : X ⟶ᴰ Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  have e := funext h
  cases f; cases g; cases e; rfl

@[ext] theorem Iso.ext {e e' : X ≅ᴰ Y} (h : ∀ i, e.app i = e'.app i) : e = e' := by
  have H := funext h
  cases e; cases e'; cases H; rfl

def id (X : BDiag A E) : X ⟶ᴰ X where
  app i := (X.obj i).id
  natural _ := by simp

def Hom.comp (g : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) : X ⟶ᴰ Z where
  app i := g.app i ∘ᵦ f.app i
  natural e := by
    rw [Bundle.Hom.comp_assoc, f.natural, ← Bundle.Hom.comp_assoc, g.natural,
      Bundle.Hom.comp_assoc]

end BDiag

scoped infixr:70 " ∘ᴰ " => BDiag.Hom.comp

namespace BDiag

variable {W X Y Z : BDiag A E}

@[simp] theorem id_app (X : BDiag A E) (i) : X.id.app i = (X.obj i).id := rfl

namespace Hom

@[simp] theorem comp_app (g : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) (i) :
    (g ∘ᴰ f).app i = g.app i ∘ᵦ f.app i := rfl

@[simp] theorem comp_id (f : X ⟶ᴰ Y) : f ∘ᴰ X.id = f := by ext1 i; simp

@[simp] theorem id_comp (f : X ⟶ᴰ Y) : Y.id ∘ᴰ f = f := by ext1 i; simp

theorem comp_assoc (h : Y ⟶ᴰ Z) (g : X ⟶ᴰ Y) (f : W ⟶ᴰ X) :
    (h ∘ᴰ g) ∘ᴰ f = h ∘ᴰ g ∘ᴰ f := by ext1 i; simp [Bundle.Hom.comp_assoc]

instance : Zero (X ⟶ᴰ Y) := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
instance : Add (X ⟶ᴰ Y) :=
  ⟨fun f g => ⟨fun i => f.app i + g.app i, fun _ => by simp [f.natural, g.natural]⟩⟩
instance : Neg (X ⟶ᴰ Y) :=
  ⟨fun f => ⟨fun i => -f.app i, fun _ => by simp [f.natural]⟩⟩

instance : Sub (X ⟶ᴰ Y) :=
  ⟨fun f g => ⟨fun i => f.app i - g.app i, fun _ => by simp [f.natural, g.natural]⟩⟩

@[simp] theorem sub_app (f g : X ⟶ᴰ Y) (i) : (f - g).app i = f.app i - g.app i := rfl
@[simp] theorem zero_app (i) : (0 : X ⟶ᴰ Y).app i = 0 := rfl
@[simp] theorem add_app (f g : X ⟶ᴰ Y) (i) : (f + g).app i = f.app i + g.app i := rfl
@[simp] theorem neg_app (f : X ⟶ᴰ Y) (i) : (-f).app i = -f.app i := rfl

instance : AddCommGroup (X ⟶ᴰ Y) where
  add_zero _ := by ext1 i; simp
  zero_add _ := by ext1 i; simp
  add_assoc _ _ _ := by ext1 i; simp [add_assoc]
  add_comm _ _ := by ext1 i; simp [add_comm]
  neg_add_cancel _ := by ext1 i; simp
  sub_eq_add_neg _ _ := by ext1 i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

def appAdd (X Y : BDiag A E) (i : I) : (X ⟶ᴰ Y) →+ (X.obj i ⟶ᵦ Y.obj i) where
  toFun f := f.app i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem sum_app {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ᴰ Y)) (i) :
    (∑ k ∈ s, f k).app i = ∑ k ∈ s, (f k).app i :=
  map_sum (appAdd X Y i) f s

@[simp] theorem zero_comp (f : X ⟶ᴰ Y) : (0 : Y ⟶ᴰ Z) ∘ᴰ f = 0 := by ext1 i; simp

@[simp] theorem comp_zero (g : Y ⟶ᴰ Z) : g ∘ᴰ (0 : X ⟶ᴰ Y) = 0 := by ext1 i; simp

@[simp] theorem add_comp (g g' : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) :
    (g + g') ∘ᴰ f = (g ∘ᴰ f) + (g' ∘ᴰ f) := by ext1 i; simp

@[simp] theorem comp_add (g : Y ⟶ᴰ Z) (f f' : X ⟶ᴰ Y) :
    g ∘ᴰ (f + f') = (g ∘ᴰ f) + (g ∘ᴰ f') := by ext1 i; simp

theorem obj_natural (f : X ⟶ᴰ Y) {i j} (e : E i j) :
    (f.app j).obj.comp (X.map e).obj = (Y.map e).obj.comp (f.app i).obj :=
  congrArg Bundle.Hom.obj (f.natural e)

theorem fiber_natural (f : X ⟶ᴰ Y) {i j} (e : E i j) :
    (f.app j).fiber.comp (X.map e).fiber = (Y.map e).fiber.comp (f.app i).fiber :=
  congrArg Bundle.Hom.fiber (f.natural e)

def compAdd (g : Y ⟶ᴰ Z) (X : BDiag A E) : (X ⟶ᴰ Y) →+ (X ⟶ᴰ Z) where
  toFun f := g ∘ᴰ f
  map_zero' := comp_zero g
  map_add' := comp_add g

def precompAdd (f : X ⟶ᴰ Y) (Z : BDiag A E) : (Y ⟶ᴰ Z) →+ (X ⟶ᴰ Z) where
  toFun g := g ∘ᴰ f
  map_zero' := zero_comp f
  map_add' _ _ := add_comp _ _ _

@[simp] theorem neg_comp (g : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) :
    (-g) ∘ᴰ f = -(g ∘ᴰ f) := map_neg (precompAdd f Z) g

@[simp] theorem comp_neg (g : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) :
    g ∘ᴰ (-f) = -(g ∘ᴰ f) := map_neg (compAdd g X) f

@[simp] theorem sub_comp (g g' : Y ⟶ᴰ Z) (f : X ⟶ᴰ Y) :
    (g - g') ∘ᴰ f = (g ∘ᴰ f) - (g' ∘ᴰ f) := map_sub (precompAdd f Z) g g'

@[simp] theorem comp_sub (g : Y ⟶ᴰ Z) (f f' : X ⟶ᴰ Y) :
    g ∘ᴰ (f - f') = (g ∘ᴰ f) - (g ∘ᴰ f') := map_sub (compAdd g X) f f'

theorem sum_comp {ι : Type*} (s : Finset ι) (g : ι → (Y ⟶ᴰ Z)) (f : X ⟶ᴰ Y) :
    (∑ i ∈ s, g i) ∘ᴰ f = ∑ i ∈ s, g i ∘ᴰ f := map_sum (precompAdd f Z) g s

theorem comp_sum {ι : Type*} (g : Y ⟶ᴰ Z) (s : Finset ι) (f : ι → (X ⟶ᴰ Y)) :
    g ∘ᴰ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ᴰ f i := map_sum (compAdd g X) f s

end Hom

namespace Iso

def hom (e : X ≅ᴰ Y) : X ⟶ᴰ Y where
  app i := (e.app i).hom
  natural := e.natural

@[simp] theorem hom_app (e : X ≅ᴰ Y) (i) : e.hom.app i = (e.app i).hom := rfl

def refl (X : BDiag A E) : X ≅ᴰ X where
  app i := .refl (X.obj i)
  natural := X.id.natural

def trans (e : X ≅ᴰ Y) (e' : Y ≅ᴰ Z) : X ≅ᴰ Z where
  app i := (e.app i).trans (e'.app i)
  natural := (e'.hom ∘ᴰ e.hom).natural

def symm (e : X ≅ᴰ Y) : Y ≅ᴰ X where
  app i := (e.app i).symm
  natural {i j} r := by
    calc
      (e.app j).symm.hom ∘ᵦ Y.map r
          = (e.app j).symm.hom ∘ᵦ Y.map r ∘ᵦ (e.app i).hom ∘ᵦ (e.app i).symm.hom := by simp
      _ = X.map r ∘ᵦ (e.app i).symm.hom := by
        rw [← Bundle.Hom.comp_assoc (Y.map r), ← e.natural]
        simp [← Bundle.Hom.comp_assoc]

@[simp] theorem refl_app (X : BDiag A E) (i) : (refl X).app i = .refl _ := rfl

@[simp] theorem trans_app (e : X ≅ᴰ Y) (e' : Y ≅ᴰ Z) (i) :
    (e.trans e').app i = (e.app i).trans (e'.app i) := rfl

@[simp] theorem symm_app (e : X ≅ᴰ Y) (i) : e.symm.app i = (e.app i).symm := rfl

@[simp] theorem refl_hom (X : BDiag A E) : (refl X).hom = X.id := rfl

@[simp] theorem trans_hom (e : X ≅ᴰ Y) (e' : Y ≅ᴰ Z) :
    (e.trans e').hom = e'.hom ∘ᴰ e.hom := rfl

@[simp] theorem symm_symm (e : X ≅ᴰ Y) : e.symm.symm = e := by ext1 i; simp

@[simp] theorem hom_symm (e : X ≅ᴰ Y) : e.hom ∘ᴰ e.symm.hom = Y.id := by ext1 i; simp

@[simp] theorem symm_hom (e : X ≅ᴰ Y) : e.symm.hom ∘ᴰ e.hom = X.id := by ext1 i; simp

theorem hom_injective : Injective (hom : (X ≅ᴰ Y) → _) := by
  intro e e' h
  ext1 i
  apply Bundle.Iso.hom_injective
  exact congrArg (fun f => f.app i) h

@[simp] theorem trans_refl (e : X ≅ᴰ Y) : e.trans (refl Y) = e := hom_injective (by simp)

@[simp] theorem refl_trans (e : X ≅ᴰ Y) : (refl X).trans e = e := hom_injective (by simp)

@[simp] theorem symm_trans (e : X ≅ᴰ Y) : e.symm.trans e = refl Y := hom_injective (by simp)

@[simp] theorem trans_symm (e : X ≅ᴰ Y) : e.trans e.symm = refl X := hom_injective (by simp)

@[simp] theorem hom_symm_assoc (e : X ≅ᴰ Y) (f : Z ⟶ᴰ Y) :
    e.hom ∘ᴰ e.symm.hom ∘ᴰ f = f := by rw [← Hom.comp_assoc]; simp

@[simp] theorem symm_hom_assoc (e : X ≅ᴰ Y) (f : Z ⟶ᴰ X) :
    e.symm.hom ∘ᴰ e.hom ∘ᴰ f = f := by rw [← Hom.comp_assoc]; simp

@[simp] theorem cancel_left (e : X ≅ᴰ Y) (f g : Z ⟶ᴰ X) :
    e.hom ∘ᴰ f = e.hom ∘ᴰ g ↔ f = g := by
  constructor
  · intro h
    rw [← symm_hom_assoc e f, h, symm_hom_assoc]
  · exact congrArg _

@[simp] theorem cancel_right (e : X ≅ᴰ Y) (f g : Y ⟶ᴰ Z) :
    f ∘ᴰ e.hom = g ∘ᴰ e.hom ↔ f = g := by
  constructor
  · intro h
    rw [← Hom.comp_id f, ← e.hom_symm, ← Hom.comp_assoc, h, Hom.comp_assoc]
    simp
  · rintro rfl
    rfl

@[simp] theorem symm_refl : (refl X).symm = refl X := by
  apply hom_injective
  simpa using (refl X).hom_symm

theorem trans_assoc (e : X ≅ᴰ Y) (e' : Y ≅ᴰ Z) (e'' : Z ≅ᴰ W) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  hom_injective (by simp [Hom.comp_assoc])

@[simp] theorem trans_symm_eq (e : X ≅ᴰ Y) (e' : Y ≅ᴰ Z) :
    (e.trans e').symm = e'.symm.trans e.symm := by
  apply hom_injective
  rw [← cancel_right (e.trans e'), symm_hom]
  simp [Hom.comp_assoc]

theorem hom_comp_eq (e : X ≅ᴰ Y) (f : Z ⟶ᴰ X) (g : Z ⟶ᴰ Y) :
    e.hom ∘ᴰ f = g ↔ f = e.symm.hom ∘ᴰ g := by
  rw [← cancel_left e f, hom_symm_assoc]

theorem comp_hom_eq (e : X ≅ᴰ Y) (f : Y ⟶ᴰ Z) (g : X ⟶ᴰ Z) :
    f ∘ᴰ e.hom = g ↔ f = g ∘ᴰ e.symm.hom := by
  rw [← cancel_right e f, Hom.comp_assoc, symm_hom, Hom.comp_id]

end Iso

section Pull
variable (v : J → I) (m : ∀ {i j}, F i j → E (v i) (v j))

@[implicit_reducible]
def pull (X : BDiag A E) : BDiag A F where
  obj i := X.obj (v i)
  map e := X.map (m e)

def Hom.pull (f : X ⟶ᴰ Y) : X.pull v m ⟶ᴰ Y.pull v m where
  app i := f.app (v i)
  natural e := f.natural (m e)

def Iso.pull (e : X ≅ᴰ Y) : X.pull v m ≅ᴰ Y.pull v m where
  app i := e.app (v i)
  natural r := e.natural (m r)

end Pull

section Relabel

variable (X : BDiag A E) {b : I → A.Bundle} (e : ∀ i, X.obj i ≅ᵦ b i)

/-- Replace vertices of a diagram via given isomorphisms. -/
@[implicit_reducible]
def relabel : BDiag A E where
  obj := b
  map {i j} r := (e j).hom ∘ᵦ X.map r ∘ᵦ (e i).symm.hom

def relabelIso : X ≅ᴰ X.relabel e where
  app := e
  natural r := by simp [relabel, Bundle.Hom.comp_assoc]

end Relabel
end BDiag
end OAI.NumberTheory.BSD
