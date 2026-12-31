module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Elementary spherical approximation kernel

Definitions for `Kernel` and `Harmonic`. We are interested in d ≥ 2;
assume complete spaces for integrals.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory

namespace Harm

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chosen point on the sphere when nonempty. -/
def basepoint (d : ℕ) : X d :=
  if h : 0 < d then axis (X d) ⟨0, h⟩ else 0

/-- Normalizing factor in the polynomial approximate identity. -/
def factor (d n : ℕ) : ℝ :=
  (∫ y, (1 + basepoint d ⬝ᵥ y) ^ n ∂(area d))⁻¹

def kernel (n : ℕ) (x y : X d) : ℝ :=
  factor d n * (1 + x ⬝ᵥ y) ^ n

def mean (n : ℕ) (f : X d → E) (x : X d) : E :=
  ∫ y, kernel n x y • f y ∂(area d)

/-- Inverse multiplier of the mean kernel at degree l ≤ n. -/
def boost (d l n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range l, ((n : ℝ) + d - 1 + i) / ((n : ℝ) - i)

end Harm

/-- Homogeneous harmonic extension to the whole space, when `IsHarm l f`. -/
def solidExt {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ) (f : X d → E) (x : X d) : E :=
  (Harm.boost d l l * Harm.factor d l) • ∫ y, (x ⬝ᵥ y) ^ l • f y ∂(area d)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
