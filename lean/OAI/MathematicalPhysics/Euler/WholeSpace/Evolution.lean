module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Forced Euler flows and vorticity support

Vanishing vorticity in Euclidean three-space is expressed by
symmetry of the spatial derivative. A single compact set containing
the vorticity and force at all times gives uniform support control.
-/

namespace OAI.MathematicalPhysics.Euler.WholeSpace

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Joint smoothness includes each endpoint in the time set. -/
structure IsForcedFlowOn (I : Set ℝ) (u : ℝ → Space → Space)
    (p : ℝ → Space → ℝ) (f : ℝ → Space → Space) : Prop where
  velocity : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)
  pressure : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry p) (t, x)
  force : ∀ t ∈ I, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry f) (t, x)
  divergence : ∀ t ∈ I, ∀ x, LinearMap.trace ℝ Space (fderiv ℝ (u t) x).toLinearMap = 0
  momentum : ∀ t ∈ I, ∀ x,
    deriv (u · x) t + fderiv ℝ (u t) x (u t x) + gradient (p t) x = f t x

def HasBoundedEnergyOn (I : Set ℝ) (u : ℝ → Space → Space) : Prop :=
  (⨆ t ∈ I, eLpNorm' (u t) 2 volume) < ⊤

def VorticityAndForceSupportedOn (I : Set ℝ) (S : ℝ → Set Space)
    (u f : ℝ → Space → Space) : Prop :=
  ∀ t ∈ I, ∀ x ∉ S t, (fderiv ℝ (u t) x).toLinearMap.IsSymmetric ∧ f t x = 0

end

end OAI.MathematicalPhysics.Euler.WholeSpace
