module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodic fields on a phase circle

The phase variable comes last. No quotient; functions with period `2 * π`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real
variable {E F : Type}

/-- Periodic in the last variable. -/
def Per (f : E × ℝ → F) : Prop :=
  ∀ x ψ, f (x, ψ + 2 * π) = f (x, ψ)

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def mean (f : E × ℝ → F) (x : E) : F :=
  (2 * π)⁻¹ • ∫ t in (0 : ℝ)..(2 * π), f (x, t)

def osc (f : E × ℝ → F) (z : E × ℝ) : F :=
  f z - mean f z.1

/-- Angular primitive, via convolution against a sawtooth.
For continuous periodic profiles (and complete target), has derivative `osc f`.
This formula, with fixed integration limits, behaves well with symbol estimates.
-/
def prim (f : E × ℝ → F) (z : E × ℝ) : F :=
  ∫ t in (0 : ℝ)..(2 * π), (t / (2 * π) - 1/2) • f (z.1, z.2 + t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc
