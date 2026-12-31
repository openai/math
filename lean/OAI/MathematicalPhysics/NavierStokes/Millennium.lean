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

public import OAI.MathematicalPhysics.NavierStokes.Millennium.Periodic
public import OAI.MathematicalPhysics.NavierStokes.Millennium.WholeSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The four Navier–Stokes alternatives

The counterexamples at each viscosity refute (A) and (B). The zero force
satisfies both force conditions in (C) and (D), so the same data also
witness breakdown. The force predicates follow Formal Conjectures.
-/

open ContDiff Set

@[expose] public section

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/--
The basic smoothness condition on the external forcing term.

The force $f(x,t)$ must be smooth ($C^\infty$) in both space and time variables
for $t \ge 0$.
-/
structure ForceCondition (f : ℝ^n → ℝ → ℝ^n) : Prop where
  /-- The force is smooth on $\mathbb{R}^n \times [0,\infty)$. -/
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)

/--
Force conditions for the Navier-Stokes problem on all of $\mathbb{R}^n$.

The force must be smooth and decay faster than any polynomial
in both space and time (condition 5 in Fefferman's paper).
-/
structure ForceConditionDecay (f : ℝ^n → ℝ → ℝ^n) : Prop extends ForceCondition f where
  /-- All derivatives of f decay faster than any polynomial in space and time (condition 5).
  For any derivative order $m$ and any decay rate $K$, there exists $C$ such that
  $\lVert \partial^m_{x,t} f(x,t) \rVert \le C/(1+\lVert x \rVert+t)^K$ for
  $t \ge 0$. -/
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

/--
Force conditions for the periodic Navier-Stokes problem on
$\mathbb{R}^n/\mathbb{Z}^n$.

The force must be smooth, 1-periodic in space, and decay in time
(conditions 8, part 1 and 9 in Fefferman's paper).
-/
structure ForceConditionPeriodic (f : ℝ^n → ℝ → ℝ^n) : Prop extends ForceCondition f where
  /-- The force is 1-periodic in space for all times $t \ge 0$ (condition 8, part 1). -/
  isOnePeriodic : ∀ t ≥ 0, IsOnePeriodic (f · t)
  /-- All derivatives of f decay faster than any polynomial in time (condition 9). -/
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + t) ^ K

/-- Negation of (A) for unforced Navier–Stokes solutions on ℝ³. -/
theorem not_navier_stokes_existence_and_smoothness_R3 (nu : ℝ) (hnu : nu > 0) :
    ¬ (∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ (f := 0) v p) := by
  obtain ⟨u₀, hu₀, h⟩ := counterexample_to_existence_and_smoothness_R3 nu hnu
  exact fun hglobal => h (hglobal u₀ hu₀)

/-- Negation of (B) for unforced Navier–Stokes solutions on ℝ³/ℤ³. -/
theorem not_navier_stokes_existence_and_smoothness_periodic (nu : ℝ) (hnu : nu > 0) :
    ¬ (∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
      ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ (f := 0) v p) := by
  obtain ⟨u₀, hu₀, h⟩ := counterexample_to_existence_and_smoothness_periodic nu hnu
  exact fun hglobal => h (hglobal u₀ hu₀)

private theorem uncurry_zero_force : ↿(0 : ℝ³ → ℝ → ℝ³) = (0 : ℝ³ × ℝ → ℝ³) := rfl

/-- (C) Breakdown of (forced) Navier–Stokes solutions on ℝ³. -/
theorem navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p) := by
  obtain ⟨u₀, hu₀, h⟩ := counterexample_to_existence_and_smoothness_R3 nu hnu
  refine ⟨u₀, 0, hu₀, ?_, h⟩
  refine ⟨⟨contDiffOn_const⟩, ?_⟩
  intro m K
  refine ⟨0, fun x t _ => ?_⟩
  simp [uncurry_zero_force]

/-- (D) Breakdown of (forced) Navier–Stokes solutions on ℝ³/ℤ³. -/
theorem navier_stokes_breakdown_periodic (nu : ℝ) (hnu : nu > 0) :
    ∃ (u₀ : ℝ³ → ℝ³) (f : ℝ³ → ℝ → ℝ³),
    InitialVelocityConditionPeriodic u₀ ∧ ForceConditionPeriodic f ∧
    ¬ (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p) := by
  obtain ⟨u₀, hu₀, h⟩ := counterexample_to_existence_and_smoothness_periodic nu hnu
  refine ⟨u₀, 0, hu₀, ?_, h⟩
  refine ⟨⟨contDiffOn_const⟩, fun _ _ _ _ => rfl, ?_⟩
  intro m K
  refine ⟨0, fun x t _ => ?_⟩
  simp [uncurry_zero_force]

end OAI.MathematicalPhysics.NavierStokes.Millennium

end
