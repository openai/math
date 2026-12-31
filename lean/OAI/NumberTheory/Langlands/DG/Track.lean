module

public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict

/-! Keeping track of arrows under strict equalities. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

universe u v w

section Track

variable {C D : Type*} [Category* C] [Category* D]

/-- Equality in the total arrow type. -/
inductive Track {X Y : C} (f : X ⟶ Y) : {X' Y' : C} → (X' ⟶ Y') → Prop
  | refl : Track f f

scoped infix:50 " ≐ " => DG.Track

namespace Track

variable {X X' X'' Y Y' Y'' Z Z' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}

theorem src (h : f ≐ g) : X = X' := by cases h; rfl
theorem tgt (h : f ≐ g) : Y = Y' := by cases h; rfl
theorem heq (h : f ≐ g) : HEq f g := by cases h; rfl
theorem eq {g : X ⟶ Y} (h : f ≐ g) : f = g := by cases h; rfl

theorem of_eq {g : X ⟶ Y} (h : f = g) : f ≐ g := by cases h; exact refl

theorem symm (h : f ≐ g) : g ≐ f := by cases h; exact refl
theorem trans {k : X'' ⟶ Y''} (h : f ≐ g) (e : g ≐ k) : f ≐ k := by cases h; exact e

theorem id (h : X = X') : 𝟙 X ≐ 𝟙 X' := by cases h; exact refl

theorem comp {a : Y ⟶ Z} {b : Y' ⟶ Z'}
    (h : f ≐ g) (j : a ≐ b) :
    f ≫ a ≐ g ≫ b := by cases h; cases j; exact refl

theorem map (h : f ≐ g) (F : C ⥤ D) : F.map f ≐ F.map g := by cases h; exact refl

def move (f : X ⟶ Y) (hx : X = X') (hy : Y = Y') : X' ⟶ Y' := hx ▸ hy ▸ f

theorem track_move (f : X ⟶ Y) (hx : X = X') (hy : Y = Y') : move f hx hy ≐ f := by
  cases hx; cases hy; exact refl

def moveIso (e : X ≅ Y) (hx : X = X') (hy : Y = Y') : X' ≅ Y' := by
  exact hx ▸ hy ▸ e

theorem track_moveIso (e : X ≅ Y) (hx : X = X') (hy : Y = Y') :
    (moveIso e hx hy).hom ≐ e.hom := by cases hx; cases hy; exact refl

theorem adjust (h : f ≐ g) (hx : X = X') (hy : Y = Y') :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by cases h; simp

theorem of_adjust (hx : X = X') (hy : Y = Y')
    (h : f ≫ eqToHom hy = eqToHom hx ≫ g) : f ≐ g := by
  cases hx; cases hy
  exact of_eq (by simpa using h)

end Track
end Track

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}

namespace Strict

variable {F G : Strict C D} {X Y : C.Obj}

theorem objCongr (h : F = G) (X : C.Obj) : F.obj X = G.obj X := by cases h; rfl

theorem track (h : F = G) (f : X ⟶ Y) : F.h.map f ≐ G.h.map f := by
  cases h; exact .refl

theorem track_comp_left {L : Strict C D} {R : Strict D E} {H : Strict C E}
    (h : R.comp L = H) (f : X ⟶ Y) :
    R.h.map (L.h.map f) ≐ H.h.map f := by
  rw [← comp_h_map]
  exact track h f

theorem track_square {B : DGCat} {L : Strict C D} {R : Strict D E}
    {L' : Strict C B} {R' : Strict B E}
    (h : R.comp L = R'.comp L') (f : X ⟶ Y) :
    R.h.map (L.h.map f) ≐ R'.h.map (L'.h.map f) := by
  rw [← comp_h_map, ← comp_h_map]
  exact track h f

end Strict

/-- Strict isomorphism. -/
structure StrictIso (C D : DGCat) where
  hom : Strict C D
  inv : Strict D C
  left : inv.comp hom = .id C
  right : hom.comp inv = .id D

namespace StrictIso

variable (e : StrictIso C D)

@[instance_reducible]
def symm : StrictIso D C := ⟨e.inv, e.hom, e.right, e.left⟩

@[instance_reducible]
def refl (C : DGCat) : StrictIso C C := ⟨.id _, .id _, rfl, rfl⟩

@[instance_reducible]
def trans (g : StrictIso D E) : StrictIso C E where
  hom := g.hom.comp e.hom
  inv := e.inv.comp g.inv
  left := by
    rw [Strict.comp_assoc, ← Strict.comp_assoc _ _ g.inv, g.left]
    exact e.left
  right := by
    rw [Strict.comp_assoc, ← Strict.comp_assoc _ _ e.hom, e.right]
    exact g.right

theorem left_obj (X : C.Obj) : e.inv.obj (e.hom.obj X) = X :=
  Strict.objCongr e.left X

theorem right_obj (Y : D.Obj) : e.hom.obj (e.inv.obj Y) = Y :=
  Strict.objCongr e.right Y

theorem injective : Function.Injective e.hom.obj :=
  Function.LeftInverse.injective e.left_obj

theorem left_track {X Y} (f : X ⟶ Y) : e.inv.h.map (e.hom.h.map f) ≐ f :=
  (Strict.track_comp_left e.left f).trans (.of_eq (Strict.id_h_map f))

theorem right_track {X Y} (f : X ⟶ Y) : e.hom.h.map (e.inv.h.map f) ≐ f :=
  e.symm.left_track f

variable {X Y : C.Obj} {X' Y' : D.Obj}

theorem inject_track {U V : C.Obj} {f : X ⟶ Y} {g : U ⟶ V}
    (h : e.hom.h.map f ≐ e.hom.h.map g) : f ≐ g :=
  (e.left_track f).symm.trans ((h.map _).trans (e.left_track _))

theorem faithful {f g : X ⟶ Y} (h : e.hom.h.map f = e.hom.h.map g) : f = g :=
  (e.inject_track (.of_eq h)).eq

theorem inv_obj (h : e.hom.obj X = X') : e.inv.obj X' = X :=
  h ▸ e.left_obj X

def lift (f : X' ⟶ Y') (hx : e.hom.obj X = X') (hy : e.hom.obj Y = Y') : X ⟶ Y :=
  Track.move (e.inv.h.map f) (e.inv_obj hx) (e.inv_obj hy)

theorem track_lift (f : X' ⟶ Y') (hx : e.hom.obj X = X') (hy : e.hom.obj Y = Y') :
    e.hom.h.map (e.lift f hx hy) ≐ f :=
  ((Track.track_move ..).map _).trans (e.right_track f)

def liftIso (f : X' ≅ Y') (hx : e.hom.obj X = X') (hy : e.hom.obj Y = Y') : X ≅ Y :=
  Track.moveIso (e.inv.h.mapIso f) (e.inv_obj hx) (e.inv_obj hy)

theorem track_liftIso (f : X' ≅ Y') (hx : e.hom.obj X = X') (hy : e.hom.obj Y = Y') :
    e.hom.h.map (e.liftIso f hx hy).hom ≐ f.hom :=
  ((Track.track_moveIso ..).map _).trans (e.right_track f.hom)

end StrictIso

end OAI.NumberTheory.Langlands.DG
