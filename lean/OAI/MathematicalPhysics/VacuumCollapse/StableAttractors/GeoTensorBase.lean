module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Component conventions for geometric computation

Vectors and covectors are both given by their components in `X d`; similarly
all rank two tensors are given by their components in `Mat d`.
These types use the default sup-norm.
`Mat` inherits the pointwise arithmetic operations of functions:
in particular use `.inv`, `.mm`, `Mat.one`, **not** `⁻¹`, `*`, `1` for matrix operations.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

abbrev Mat (d : ℕ) (e : ℕ := d) := Fin d → X e

variable {d e f : ℕ}

namespace Mat

/-- Bridge to Mathlib matrices; unlike `Mat`, these do not use pointwise
multiplication. -/
def toMatrix (A : Mat d e) : Matrix (Fin d) (Fin e) ℝ := Matrix.of A

def one (d : ℕ) : Mat d := fun i j => if i = j then 1 else 0

def mm (A : Mat d e) (B : Mat e f) : Mat d f :=
  fun i j => ∑ k, A i k * B k j

def mv (A : Mat d e) (x : X e) : X d := fun i => ∑ j, A i j * x j

def tp (A : Mat d e) : Mat e d := fun i j => A j i

def det (A : Mat d) : ℝ := A.toMatrix.det

/-- Matrix inverse (zero when singular). -/
def inv (A : Mat d) : Mat d := fun i j => A.toMatrix⁻¹ i j

def tr (A : Mat d) : ℝ := ∑ i, A i i

/-- Evaluate a bilinear form. -/
def bil (A : Mat d e) (x : X d) (y : X e) : ℝ :=
  ∑ i, ∑ j, A i j * x i * y j

/-- Pullback of a covariant 2-tensor. -/
def pull (g : Mat d) (A : Mat d e) : Mat e :=
  A.tp.mm (g.mm A)

def Symm (g : Mat d) : Prop := ∀ i j, g i j = g j i

/-- Nondegenerate symmetric bilinear form; no signature imposed. -/
structure IsMetric (g : Mat d) : Prop where
  symm : g.Symm
  det : g.det ≠ 0

structure PosDef (g : Mat d) : Prop where
  symm : g.Symm
  pos : ∀ v ≠ 0, 0 < g.bil v v

/-- Trace of a covariant 2-tensor using the metric `g`. -/
def trace (g h : Mat d) : ℝ := ∑ i, ∑ j, g.inv i j * h i j

/-- Pair covariant 2-tensors using the metric `g`. -/
def pair (g h k : Mat d) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ b, g.inv i a * g.inv j b * h i j * k a b

end Mat

/-- Coordinate Jacobian: column `j` is the partial in direction `j`. -/
def jac (F : X d → X e) (x : X d) : Mat e d :=
  fun i j => fderiv ℝ F x (Pi.single j 1) i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
