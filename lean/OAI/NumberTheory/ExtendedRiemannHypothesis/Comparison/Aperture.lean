module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

/-!
# Aperture for reading digits

Definitions from "Precision and the read profile". Write the slopes
conditions without division.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/-- Aperture Ω. -/
def aperture : Set Plane :=
  {P | 0 < P 0 ∧ 2 * P 0 ≤ P 1 ∧ P 1 ≤ 3 * P 0}

/-- Widened aperture Ω⁺. -/
def aperturePlus : Set Plane :=
  {P | 0 < P 0 ∧ 1.9 * P 0 ≤ P 1 ∧ P 1 ≤ 3.1 * P 0}

/-- Aperture mass Δ. -/
def apertureMass : ℝ := ∫ P in aperture, P 0 ∂angular

/-- Constraints (a:F) on an already nonnegative read profile. -/
structure ApertureProfile (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  eqOn {P : Plane} : P ∈ aperture → F P = P 0
  outside {P : Plane} : P ∉ aperturePlus → F P = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
