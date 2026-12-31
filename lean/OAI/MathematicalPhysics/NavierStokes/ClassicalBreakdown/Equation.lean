module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

open Set Function _root_.MeasureTheory
open scoped ContDiff

namespace ClassicalBreakdown

/-- Unforced equations on positive (open) times `I`; velocity continuous
up to and attaining its initial value. Space-time smoothness (of both pressure
and velocity) is only required at positive times.
We include a uniform kinetic energy bound `E`. -/
structure SolvesClassically (ν : ℝ) (a : R3 → R3) (I : Set ℝ)
    (u : ℝ → R3 → R3) (p : ℝ → R3 → ℝ) (E : ℝ) : Prop where
  init : u 0 = a
  cont : ContinuousOn (uncurry u) (insert 0 I ×ˢ univ)
  smooth : ContDiffOn ℝ ∞ (uncurry u) (I ×ˢ univ)
  smooth_p : ContDiffOn ℝ ∞ (uncurry p) (I ×ˢ univ)
  solenoidal : ∀ t ∈ I, ∀ x, coordDivergence (u t) x = 0
  equation : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x)
    (ν • coordLaplacian (u t) x - advect (u t) (u t) x - grad (p t) x) t
  square_integrable : ∀ t ∈ I, Integrable (fun x => ‖u t x‖ ^ 2)
  energy : ∀ t ∈ I, ∫ x, ‖u t x‖ ^ 2 ≤ E

/-- Existence of smooth compactly supported solenoidal data for which there
is no smooth global solution with uniformly bounded kinetic energy.

* Whole space ℝ³. External force identically zero.
* No bounds required in `SolvesClassically` on pressure or derivatives.
* We include explicitly the decay condition for every mixed partial derivative
  of the datum, automatic for smooth compactly supported fields. -/
def UnforcedBreakdown : Prop :=
  ∀ ν : ℝ, 0 < ν →
    ∃ a : R3 → R3,
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∀ (is : List (Fin 3)) (K : ℝ), ∃ C > (0 : ℝ),
        ∀ x, ‖iteratedPartialDeriv is a x‖ ≤ C * (1 + ‖x‖) ^ (-K)) ∧
      (∀ x, coordDivergence a x = 0) ∧
      ¬ ∃ u p E, SolvesClassically ν a (Ioi 0) u p E

end ClassicalBreakdown

end

end OAI.MathematicalPhysics.NavierStokes
