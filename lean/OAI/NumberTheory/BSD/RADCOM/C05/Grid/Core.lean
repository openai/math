module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Grids and compatible sections

A grid on shape `s` lives at faces which are nodes (points or curves).
We extend it to all faces by taking compatible sections.
In a suitable rank category the limits we need for this exist (proved separately
using root points and finite tests).

Here we use as the "star" of a face all nodes which refine it, including shrinking
walls.

All faces and nodes here have rational thickness, independently of whether
we are allowing real thickness and widths (`rw`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet
open scoped Classical

variable {k : Kinds}

namespace Shape

/-- Grid domain at nodes. -/
def dom (s : Shape k) (rw : Bool) : GridDom where
  toWallDom := s.wall rw
  Allows := s.Allows
  Node := s.Node

/-- Grid domain on all faces. -/
def all (s : Shape k) (rw : Bool) : GridDom :=
  { s.dom rw with Node := s.IsFace }

end Shape

namespace Grid

variable {T : Tower} {C : Sheet} (W : Grid T C)

/-- Compatible tuple on faces selected by `d`. No conditions elsewhere. -/
structure Compatible (d : Face → Prop) (A : HMat ℕ) (x : Face → C.El) : Prop where
  mem {F} : d F → x F ∈ (W.X F A).full
  res {F G} : d F → d G → G.Refines F → W.res F G A (x F) = x G

/-- The object `X` and evaluation arrows `π` represent compatible tuples.
This asks not only for a limit cone in the category but also that it is a limit
cone concretely on sheet elements. -/
structure IsLimit (d : Face → Prop) (A : HMat ℕ) (X : C.Ob) (π : Face → C.Arr) : Prop where
  on {F} : d F → (π F :ₒ X ⟶ W.X F A)
  res {F G} : d F → d G → G.Refines F → W.res F G A ⊚ π F = π G
  ext {x y} : x ∈ X.full → y ∈ X.full → (∀ ⦃F⦄, d F → π F x = π F y) → x = y
  lift {x} : W.Compatible d A x → ∃ y ∈ X.full, ∀ ⦃F⦄, d F → π F y = x F
  lift_arr {Y : C.Ob} {f : Face → C.Arr} :
    (∀ ⦃F⦄, d F → (f F :ₒ Y ⟶ W.X F A)) →
    (∀ ⦃F G⦄, d F → d G → G.Refines F → W.res F G A ⊚ f F = f G) →
    ∃ g, (g :ₒ Y ⟶ X) ∧ ∀ ⦃F⦄, d F → π F ⊚ g = f F

/-! ## Construction of sections (raw) -/

def Star (nodes : Face → Prop) (F G : Face) : Prop :=
  nodes G ∧ G.Refines F

structure Cone (C : Sheet) where
  X : C.Ob
  π : Face → C.Arr

/-- A limit cone for `d` when one exists. -/
def limitCone (d : Face → Prop) (A : HMat ℕ) : Cone C :=
  @Classical.epsilon _ ⟨⟨0, fun _ => (0 : C.Ob).id⟩⟩ (fun L => W.IsLimit d A L.X L.π)

def Cone.lift (L : Cone C) (d : Face → Prop) (X : C.Ob) (f : Face → C.Arr) : C.Arr :=
  @Classical.epsilon _ ⟨X.id⟩ (fun g => (g :ₒ X ⟶ L.X) ∧ ∀ ⦃F⦄, d F → L.π F ⊚ g = f F)

/-- Limit cone on `Star`, agreeing with the tautological cone at nodes. -/
def starCone (nodes : Face → Prop) (F : Face) (A : HMat ℕ) : Cone C :=
  if nodes F then ⟨W.X F A, fun G => W.res F G A⟩
  else W.limitCone (Star nodes F) A

/-- Extend by compatible sections. -/
@[irreducible] def complete (nodes : Face → Prop) : Grid T C :=
  let L := W.starCone nodes
  { wall := fun F => if nodes F then W.wall F else
      { X := fun A => (L F A).X
        d := fun p A =>
          (L F (A + p.wt)).lift (Star nodes F) (L F A).X
            (fun G => W.d G p A ⊚ (L F A).π G) }
    mark := fun F => if nodes F then W.mark F else
      fun H A t =>
        (L F (A + H)).lift (Star nodes F) (L F A).X
          (fun G => W.mark G H A t ⊚ (L F A).π G)
    res := fun F => if nodes F then W.res F else
      fun G A => if nodes G then (L F A).π G else
        (L G A).lift (Star nodes G) (L F A).X (L F A).π }

abbrev sections (s : Shape k) : Grid T C := W.complete s.Node

variable {nodes : Face → Prop} {F : Face}

theorem complete_wall (h : nodes F) : (W.complete nodes).wall F = W.wall F := by
  simp only [complete, ite_eq_left h]

theorem complete_mark (h : nodes F) : (W.complete nodes).mark F = W.mark F := by
  simp only [complete, ite_eq_left h]

theorem complete_res (h : nodes F) : (W.complete nodes).res F = W.res F := by
  simp only [complete, ite_eq_left h]

theorem complete_X (h : nodes F) : (W.complete nodes).X F = W.X F :=
  congrArg WallRep.X (W.complete_wall h)

variable [C.Length]

/-- Volume (not divided by mass). -/
def vol (s : Shape k) (F : Face) (A : HMat ℕ) : ℝ :=
  ((W.sections s).X F A).rk

/-- Relative volume, where mass is positive. -/
def ratio (s : Shape k) (m : ℝ) (F : Face) (A : HMat ℕ) : ℝ :=
  W.vol s F A / (m * s.cap F A)

/-- Deficit per unit mass, where mass is positive. -/
def deficit (s : Shape k) (m : ℝ) (F : Face) (A : HMat ℕ) : ℝ :=
  s.cap F A - W.vol s F A / m

/-- Full along a face. -/
def Full (s : Shape k) (rw : Bool) (m : ℝ) (F : Face) : Prop :=
  ∀ ⦃A⦄, s.Valid rw A → W.vol s F A = m * s.cap F A

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
