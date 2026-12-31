module

public import OAI.NumberTheory.Langlands.DG.Track
public import OAI.NumberTheory.Langlands.DG.Linear

/-!
# Cords

Total arrows unburden calculations with endpoint equalities.
All arrows here are in the homotopy category. We totalize composition
by zero if endpoints do not align.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

/-- A total arrow. -/
structure Cord (C : DGCat.{0}) where
  src : C.Obj
  tgt : C.Obj
  hom : src ⟶ tgt

variable {C D E : DGCat.{0}} {X Y Z W : C.Obj}

@[instance_reducible]
def cord (f : X ⟶ Y) : Cord C := ⟨X, Y, f⟩

namespace Cord

theorem track {f : X ⟶ Y} {g : Z ⟶ W} (h : cord f = cord g) : f ≐ g := by
  cases h
  exact .refl

theorem eq {f g : X ⟶ Y} (h : cord f = cord g) : f = g := (track h).eq

theorem congr {f g : X ⟶ Y} (h : f = g) : cord f = cord g := congrArg cord h

def asHom (x : Cord C) (s : x.src = X) (t : x.tgt = Y) : X ⟶ Y := Track.move x.hom s t

theorem asHom_cord (x : Cord C) (s : x.src = X) (t : x.tgt = Y) :
    cord (x.asHom s t) = x := by cases s; cases t; rfl

def Invertible (x : Cord C) : Prop := IsIso x.hom

def asIso (x : Cord C) (s : x.src = X) (t : x.tgt = Y) (h : x.Invertible) : X ≅ Y :=
  Track.moveIso (@CategoryTheory.asIso _ _ _ _ _ h) s t

theorem asIso_cord (x : Cord C) (s : x.src = X) (t : x.tgt = Y) (h : x.Invertible) :
    cord (x.asIso s t h).hom = x := by cases s; cases t; rfl

@[instance_reducible]
def id (X : C.Obj) : Cord C := cord (𝟙 X)

open Classical in
@[instance_reducible]
def seq (x y : Cord C) : Cord C :=
  cord (x.hom ≫ (if h : x.tgt = y.src then eqToHom h else 0) ≫ y.hom)

end Cord

scoped infixr:80 " ≫ₛ " => DG.Cord.seq

namespace Cord

@[simp] theorem src_cord (f : X ⟶ Y) : (cord f).src = X := rfl
@[simp] theorem tgt_cord (f : X ⟶ Y) : (cord f).tgt = Y := rfl
@[simp] theorem hom_cord (f : X ⟶ Y) : (cord f).hom = f := rfl
@[simp] theorem src_id (X : C.Obj) : (id X).src = X := rfl
@[simp] theorem tgt_id (X : C.Obj) : (id X).tgt = X := rfl
@[simp] theorem src_seq (x y : Cord C) : (x ≫ₛ y).src = x.src := rfl
@[simp] theorem tgt_seq (x y : Cord C) : (x ≫ₛ y).tgt = y.tgt := rfl

theorem seq_cord (f : X ⟶ Y) (g : Y ⟶ Z) :
    cord f ≫ₛ cord g = cord (f ≫ g) := by simp [seq]

@[simp] theorem id_seq (x : Cord C) : id x.src ≫ₛ x = x :=
  (seq_cord _ x.hom).trans (congr (Category.id_comp _))

@[simp] theorem seq_id (x : Cord C) : x ≫ₛ id x.tgt = x :=
  (seq_cord x.hom _).trans (congr (Category.comp_id _))

@[simp] theorem seq_assoc (x y z : Cord C) : (x ≫ₛ y) ≫ₛ z = x ≫ₛ y ≫ₛ z := by
  simp only [seq, hom_cord, tgt_cord, src_cord, Category.assoc]

@[elab_as_elim]
theorem pair {motive : ∀ x y : Cord C, x.tgt = y.src → Prop}
    (x y : Cord C) (h : x.tgt = y.src)
    (cords : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), motive (cord f) (cord g) rfl) :
    motive x y h := by
  rcases x with ⟨X,Y,f⟩
  rcases y with ⟨Y',Z,g⟩
  cases h
  exact cords f g

theorem Invertible.seq {x y : Cord C} (p : x.Invertible) (q : y.Invertible)
    (h : x.tgt = y.src) : (x ≫ₛ y).Invertible := by
  induction x, y, h using pair with
  | cords f g =>
    rw [seq_cord]
    have : IsIso f := p
    have : IsIso g := q
    exact inferInstanceAs (IsIso (f ≫ g))

@[instance_reducible]
def map (F : C.Obj ⥤ D.Obj) (x : Cord C) : Cord D :=
  cord (F.map x.hom)

theorem map_id (F : C.Obj ⥤ D.Obj) (X : C.Obj) :
    map F (id X) = id (F.obj X) :=
  congr (F.map_id X)

theorem map_seq (F : C.Obj ⥤ D.Obj) (x y : Cord C) (h : x.tgt = y.src) :
    map F (x ≫ₛ y) = map F x ≫ₛ map F y := by
  induction x, y, h using pair with
  | cords f g =>
    rw [seq_cord, map, map, map, seq_cord]
    exact congr (F.map_comp _ _)

theorem Invertible.map {x : Cord C} (p : x.Invertible) (F : C.Obj ⥤ D.Obj) :
    (map F x).Invertible :=
  have : IsIso x.hom := p
  inferInstanceAs (IsIso (F.map x.hom))

end Cord

namespace Strict

variable (F : Strict C D)

@[instance_reducible]
def wire (x : Cord C) : Cord D := Cord.map F.h x

@[simp] theorem src_wire (x : Cord C) : (F.wire x).src = F.obj x.src := rfl
@[simp] theorem tgt_wire (x : Cord C) : (F.wire x).tgt = F.obj x.tgt := rfl

theorem wire_id (X : C.Obj) : F.wire (.id X) = .id (F.obj X) :=
  Cord.map_id F.h X

theorem wire_seq (x y : Cord C) (h : x.tgt = y.src) :
    F.wire (x ≫ₛ y) = F.wire x ≫ₛ F.wire y :=
  Cord.map_seq F.h x y h

theorem id_wire (x : Cord C) : (id C).wire x = x :=
  Cord.congr (id_h_map x.hom)

theorem comp_wire (G : Strict D E) (x : Cord C) :
    (G.comp F).wire x = G.wire (F.wire x) :=
  Cord.congr (F.comp_h_map G x.hom)

end Strict

theorem Cord.Invertible.wire {x : Cord C} (p : x.Invertible) (F : Strict C D) :
    (F.wire x).Invertible := p.map F.h

namespace StrictIso

variable (e : StrictIso C D)

theorem left_wire (x : Cord C) : e.inv.wire (e.hom.wire x) = x := by
  rw [← Strict.comp_wire, e.left, Strict.id_wire]

theorem right_wire (x : Cord D) : e.hom.wire (e.inv.wire x) = x := e.symm.left_wire x

theorem inject_wire : Function.Injective e.hom.wire :=
  Function.LeftInverse.injective e.left_wire

def liftWire (x : Cord D) (s : e.hom.obj X = x.src) (t : e.hom.obj Y = x.tgt)
    (h : x.Invertible) : X ≅ Y :=
  (e.inv.wire x).asIso (e.inv_obj s) (e.inv_obj t) (h.wire _)

theorem wire_liftWire (x : Cord D) (s : e.hom.obj X = x.src) (t : e.hom.obj Y = x.tgt)
    (h : x.Invertible) : e.hom.wire (cord (e.liftWire x s t h).hom) = x := by
  rw [liftWire, Cord.asIso_cord, right_wire]

end StrictIso

end OAI.NumberTheory.Langlands.DG
