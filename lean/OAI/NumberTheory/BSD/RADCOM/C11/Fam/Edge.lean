module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Good

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG Sheet CategoryTheory

variable {k : Type} [Field k] {X Y Z : Space k}

namespace Spot

variable {π : Y ⟶ X}

/-- An edge of the operator point, e.g. along a coordinate direction. -/
structure Edge (Q : Spot Y) (π : Y ⟶ X) where
  spot : Spot X
  map : spot.Map Q π

variable {P : Spot X} {Q : Spot Y} {R : Spot Z}

def Map.comp {ρ : Z ⟶ Y} (f : P.Map Q π) (g : Q.Map R ρ) :
    P.Map R (ρ ≫ π) where
  φ := g.φ.comp f.φ
  compat := by
    change (Spec.map g.φ ≫ Spec.map f.φ) ≫ P.y = _
    rw [Category.assoc, f.compat, ← Category.assoc, g.compat, Category.assoc]

/-- Transport edge along another map of operator points. -/
def Edge.comp {ρ : Z ⟶ Y} (e : Q.Edge π) (g : Q.Map R ρ) :
    R.Edge (ρ ≫ π) :=
  ⟨e.spot, e.map.comp g⟩

/-- Congruence. -/
def Edge.congr {π' : Y ⟶ X} (e : Q.Edge π) (h : π = π') : Q.Edge π' :=
  ⟨e.spot, e.map.φ, h ▸ e.map.compat⟩

/-- Restrict operating point to coordinates π without changing algebra. -/
def restrict (Q : Spot Y) (π : Y ⟶ X) : Spot X where
  A := Q.A
  y := Q.y ≫ π
  ff := Q.ff

def selfEdge (Q : Spot Y) (π : Y ⟶ X) : Q.Edge π :=
  ⟨Q.restrict π, AlgHom.id k Q.A, rfl⟩

end Spot

namespace Op

variable {C : Sheet} [C.Linear k] {W : C.Ob} {S : Shell C} {π : Y ⟶ X}

/-- Restrict along an edge. -/
def edge (Q : Op W Y) (e : Q.Edge π) : Op W X where
  toSpot := e.spot
  act := Q.act.comp e.map.φ

/-- All actors from an edge are integral. -/
def Pure (Q : Op W Y) (c : Chart S ℝ) (F : S.F) (e : Q.Edge π) : Prop :=
  ∀ a : e.spot.A, c.Integral F F (Q.act (e.map.φ a)).arr

variable {Q : Op W Y} {e : Q.Edge π} {c : Chart S ℝ} {F : S.F}

theorem Pure.integral (h : Q.Pure c F e) : (Q.edge e).Integral c F := h

end Op

end OAI.NumberTheory.BSD.RADCOM.C11
