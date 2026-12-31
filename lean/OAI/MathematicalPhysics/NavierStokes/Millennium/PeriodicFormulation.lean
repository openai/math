/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.Formulation

/-!
# Counterexample to periodic Navier–Stokes existence and smoothness

This is the negation of option (B) of the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjectures/Millennium/NavierStokes.lean#L313-L318),
at each positive viscosity. We retain its definitions in the same namespace as the
whole-space challenge. The force is zero. Both velocity and pressure must be
one-periodic in each spatial coordinate, and the equations hold also at time zero.
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

@[expose] public noncomputable section

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- Period one in each coordinate. -/
def IsOnePeriodic {α : Sort*} (f : ℝ^n → α) : Prop :=
  ∀ x i, f (x + EuclideanSpace.single i 1) = f x

/-- Smooth, divergence-free, unit-periodic initial velocity. -/
structure InitialVelocityConditionPeriodic (u₀ : ℝ^n → ℝ^n) : Prop extends
    InitialVelocityCondition u₀ where
  /-- The initial velocity is 1-periodic in each direction (condition 8, part 1). -/
  isOnePeriodic : IsOnePeriodic u₀

/-- A smooth solution with unit-periodic velocity and pressure. -/
structure NavierStokesExistenceAndSmoothnessPeriodic
    (nu : ℝ) (u₀ : ℝ^n → ℝ^n) (f : ℝ^n → ℝ → ℝ^n)
    (v : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop
  extends NavierStokesExistenceAndSmoothness nu u₀ f v p where
  /-- The velocity is 1-periodic in space for all times $t \ge 0$ (condition 10). -/
  isOnePeriodic_velocity : ∀ t ≥ 0, IsOnePeriodic (v · t)
  /-- The pressure is 1-periodic in space for all times $t \ge 0$ (Clay errata). -/
  isOnePeriodic_pressure : ∀ t ≥ 0, IsOnePeriodic (p · t)

end

end OAI.MathematicalPhysics.NavierStokes.Millennium
