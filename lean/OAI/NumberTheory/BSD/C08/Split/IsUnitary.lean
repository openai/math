module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Target groups for cocycle correction
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C08.Split

/-- Isometric, as a group, to the full unitary group of a
finite-dimensional real C-star-algebra. -/
def IsUnitary (K : Type) [Group K] [MetricSpace K] : Prop :=
  ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℝ A)
    (_ : StarRing A) (_ : CStarRing A) (_ : FiniteDimensional ℝ A)
    (e : K ≃* unitary A), Isometry e

end OAI.NumberTheory.BSD.C08.Split
