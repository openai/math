module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Plane waves

Operators used in parts K and L of the visible-collapse reference.
Surface integrals here use area, not probability.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory
open scoped Real

/-- Oscillatory spherical averaging, normalized to unit endpoint coefficients. -/
def sphereT (z : ℝ) (f : X 3 → ℂ) (x : X 3) : ℂ :=
  (Complex.I * z / (2 * π)) * ∫ ω, Complex.exp (Complex.I * z * ↑(x ⬝ᵥ ω)) * f ω ∂(area 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Plane wave synthesis from a profile on time × sphere. -/
def planeLift (f : X 4 → E) (x : X 4) : E :=
  ((2 * π)⁻¹ : ℝ) • ∫ ω, pd 0 f (X.cons (x 0 + X.tail x ⬝ᵥ ω) ω) ∂(area 3)

/-- Difference from the sum of outgoing and ingoing profiles, at radius r. -/
def planeErr (r : ℝ) (f : X 4 → E) (x : X 4) : E :=
  r • planeLift f (X.cons (x 0) (r • X.tail x))
    - f (X.cons (x 0 + r) (X.tail x))
    + f (X.cons (x 0 - r) (-X.tail x))

/-- Smooth profile with compact temporal support on sphere. -/
structure PlaneData (f : X 4 → E) : Prop where
  smooth : COn ⊤ f (shellT 3)
  supp : ∃ T : ℝ, ∀ x ∈ shellT 3, T < |x 0| → f x = 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
