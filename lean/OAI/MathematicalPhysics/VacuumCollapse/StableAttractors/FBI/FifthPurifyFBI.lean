module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX

/-!
# Coherent-state phase-space transform

Far.2 variant: Gaussian window transform, for spacetime energy estimate.
Coordinates (x, κ) with κ normalized; ordinary frequency is r κ. Window
width is the inverse square root of r. No normalizing prefactors.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI

set_option autoImplicit false

variable {d : ℕ}

def kernel (r : ℝ) (z : X d × X d) (y : X d) : ℂ :=
  let η := y - z.1
  Complex.exp (-(r : ℂ) * (↑(η ⬝ᵥ η) / 2 + Complex.I * (z.2 ⬝ᵥ η)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def window (r : ℝ) (u : X d → E) (z : X d × X d) : E :=
  ∫ y, kernel r z y • u y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FBI
