module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Definitions for the ODE library

Common convention: `v t x` is the velocity at time `t` and position `x`, and
`Ode.flow v s t x` advances the state `x` from time `s` to time `t` whenever
the solution exists (through regular points; see `Ode.Flows`). Intervals
have no preferred direction.

The parameter space in `Joint` can be an arbitrary topological space.
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Function Set
open scoped Topology

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint continuity of derivatives through order `k` in the second argument, locally.
E.g. for convergence in C^k take a one-point compactification as parameter. -/
def Joint (k : ℕ∞) (f : P → E → F) (p : P) (x : E) : Prop :=
  ∀ j : ℕ, (j : ℕ∞) ≤ k →
    ∀ᶠ q : P × E in 𝓝 (p, x),
      ContDiffAt ℝ j (f q.1) q.2 ∧
      ContinuousAt (fun z : P × E ↦ iteratedFDeriv ℝ j (f z.1) z.2) q

namespace Ode

/-- Joint continuity and uniform spatial Lipschitz continuity near `(t,x)`. -/
def Regular (v : ℝ → E → E) (t : ℝ) (x : E) : Prop :=
  (∀ᶠ q in 𝓝 (t, x), ContinuousAt (uncurry v) q) ∧
    ∃ L : ℝ, ∀ᶠ q : ℝ × E × E in 𝓝 (t, x, x),
      dist (v q.1 q.2.1) (v q.1 q.2.2) ≤ L * dist q.2.1 q.2.2

/-- A solution at regular points. -/
def Sol (v : ℝ → E → E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, Regular v t (x t) ∧ HasDerivWithinAt x (v t (x t)) I t

/-- Domain of `flow v s t x`: existence of solution on the closed interval. -/
def Flows (v : ℝ → E → E) (s t : ℝ) (x : E) : Prop :=
  ∃ y, Sol v y (uIcc s t) ∧ y s = x

/-- Advance the state `x` from `s` to `t`, if `Flows v s t x`. -/
def flow (v : ℝ → E → E) (s t : ℝ) (x : E) : E := by
  classical
  exact if h : Flows v s t x then h.choose t else x

/-- Linear propagator, from `s` to `t`. Use where `A` is continuous near the interval. -/
def prop (A : ℝ → E →L[ℝ] E) (s t : ℝ) : E →L[ℝ] E :=
  flow (fun r U ↦ (A r).comp U) s t (.id ℝ E)

end Ode

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
