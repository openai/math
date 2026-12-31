module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Smooth toroidal shells in Euclidean space
-/

namespace OAI.Geometry.Euclidean

@[expose] public noncomputable section

open Set
open scoped ContDiff

/-- The points at distance between 1 and 2 from the horizontal circle of radius 4. -/
def toroidalShell : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) - 4) ^ 2 + (x 2) ^ 2 ∈ Icc 1 4}

/-- The parametrization is a smooth embedding on a neighborhood of the shell. -/
def IsToroidalShell (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (F : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ toroidalShell ⊆ U ∧ S = F '' toroidalShell ∧
    ContDiffOn ℝ ∞ F U ∧ InjOn F U ∧
    ∀ x ∈ U, Function.Injective (fderiv ℝ F x)

end

end OAI.Geometry.Euclidean
