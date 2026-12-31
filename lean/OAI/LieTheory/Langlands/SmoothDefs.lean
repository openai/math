module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Differentiability on matrix Lie groups

Basic definitions used across the papers. We work entirely with exponential
coordinates, not manifold typeclasses. With `[IsMatrixLie G]` the coordinates
are analytic near every point, so the definitions below give ordinary real
smoothness. This file contains only definitions; in particular it does not depend
on the proof of existence of these coordinates.

For a normed-space valued function the basic predicates are `IsC` and
`Smooth`; locally `IsCAt`. For a map into a Lie group (from a real
normed space) use `PlotAt`. These two notions interact to allow smooth
compositions without any extra structures on products.
-/

@[expose] public section
noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map into a matrix Lie group is a `C^n` plot at a point if, near there,
it admits a `C^n` expression (at that point) in exponential coordinates. -/
def PlotAt (n : WithTop ℕ∞) (p : E → G) (x : E) : Prop :=
  ContinuousAt p x ∧ ContDiffAt ℝ n (fun y => LieAlg.log ((p x)⁻¹ * p y)) x

/-- Global real differentiability class `C^n` on a matrix Lie group.
We require smoothness in the exponential variables everywhere. -/
def IsC (n : WithTop ℕ∞) (f : G → E) : Prop :=
  ∀ g, ContDiff ℝ n (fun X => f (g * LieAlg.exp X))

abbrev Smooth (f : G → E) := IsC ∞ f

/-- Local real differentiability class `C^n` at one point (with the convention
of mathlib's `ContDiffAt` at order infinity). -/
def IsCAt (n : WithTop ℕ∞) (f : G → E) (g : G) : Prop :=
  ContDiffAt ℝ n (fun X => f (g * LieAlg.exp X)) 0

/-- Differential in the left-invariant trivialization. -/
def leftD (f : G → E) (g : G) : LieAlg G →L[ℝ] E :=
  fderiv ℝ (fun X => f (g * LieAlg.exp X)) 0

/-- Differential in the right-invariant trivialization. -/
def rightD (f : G → E) (g : G) : LieAlg G →L[ℝ] E :=
  fderiv ℝ (fun X => f (LieAlg.exp X * g)) 0

/-- Derivative in the direction of the left-invariant field X.
Equivalently, infinitesimal right translation by X. -/
def leftDeriv (X : LieAlg G) (f : G → E) (g : G) : E :=
  leftD f g X

/-- Derivative in the direction of the right-invariant field X. -/
def rightDeriv (X : LieAlg G) (f : G → E) (g : G) : E :=
  rightD f g X

def leftItr (xs : List (LieAlg G)) (f : G → E) : G → E :=
  xs.foldr leftDeriv f

def rightItr (xs : List (LieAlg G)) (f : G → E) : G → E :=
  xs.foldr rightDeriv f

/-- `i`th derivative in exponential coordinates (belongs to the symmetric jet;
not in general an unsymmetrized iterated directional derivative). -/
def leftJet (i : ℕ) (f : G → E) (g : G) :=
  iteratedFDeriv ℝ i (fun X => f (g * LieAlg.exp X)) 0

/-- Uniform norm through order `n`, intended for maps with compact support. -/
def smoothNorm (n : ℕ) (f : G → E) : ℝ :=
  ⨆ g, ⨆ i : {i : ℕ // i ≤ n}, ‖leftJet i.1 f g‖

end OAI.LieTheory.Langlands
