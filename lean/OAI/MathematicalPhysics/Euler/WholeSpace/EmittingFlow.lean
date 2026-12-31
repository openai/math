module

public import OAI.MathematicalPhysics.Euler.WholeSpace.Evolution
public import OAI.Analysis.Harmonic.GradientJet
public import OAI.Analysis.Calculus.JetBounds.UniformDerivativeBound
public import OAI.Geometry.Euclidean.ToroidalShell

/-!
# Emission by a moving layer

The observation ball travels with velocity −v. In its rest frame the
observed field is b(t, x − tv) + v. The approximation concerns all the
Cartesian coefficients through degree d, uniformly in this moving frame.
-/

namespace OAI.MathematicalPhysics.Euler.WholeSpace

@[expose] public noncomputable section

open Set Analysis.Calculus Analysis.Harmonic Geometry.Euclidean
open _root_.MeasureTheory
open scoped ContDiff

/-- The Cartesian jet in the moving frame. -/
def movingJet (d : ℕ) (b : ℝ → Space → Space) (v : Space) (t : ℝ) : FieldJet 3 d :=
  fieldJet d (fun x => b t (x - t • v) + v)

/-- A moving layer carries the force and the vorticity. X sends particles
from time s to time t, so the bound on X also bounds the inverse on the layer. -/
structure IsEmittingFlow {d : ℕ} (I : Set ℝ) (target : ℝ → FieldJet 3 d) (k : ℕ)
    (cost accuracy : ℝ) (v : Space) (b : ℝ → Space → Space) (p : ℝ → Space → ℝ)
    (f vort : ℝ → Space → Space) (S : ℝ → Set Space) (X : ℝ → ℝ → Space → Space) : Prop where
  euler : IsForcedFlowOn I b p f
  energy : (⨆ t ∈ I, eLpNorm' (b t) 2 volume) < ⊤
  vorticity : ∀ t ∈ I, ∀ x,
    let D := fun i => fderiv ℝ (b t) x (EuclideanSpace.single i 1)
    vort t x = !₂[D 1 2 - D 2 1, D 2 0 - D 0 2, D 0 1 - D 1 0]
  compact : ∀ t ∈ I, IsCompact (S t)
  shape : ∀ t ∈ I, IsToroidalShell (S t)
  transport : ∀ s ∈ I, ∀ t ∈ I, X s t '' S s = S t
  contains : ∀ t ∈ I, Function.support (vort t) ∪ Function.support (f t) ⊆ interior (S t)
  avoids : ∀ t ∈ I, Disjoint (S t) (Metric.closedBall (-(t • v)) (1 / 2))
  particles : ∀ s ∈ I, ∀ t ∈ I, ∀ x, X s s x = x ∧
    HasDerivWithinAt (X s · x) (b t (X s t x)) I t ∧ X t s (X s t x) = x
  radius : ∀ t ∈ I, S t ⊆ Metric.closedBall 0 cost
  speed : ‖v‖ ≤ cost
  velocity_bound : HasCkBoundOn k (Function.uncurry b) (I ×ˢ univ) cost
  vorticity_bound : HasCkBoundOn k (Function.uncurry vort) (I ×ˢ univ) cost
  map_bound : ∀ s ∈ I, ∀ t ∈ I, HasCkBoundOn k (X s t) (S s) cost
  force_bound : HasCkBoundOn k (Function.uncurry f) (I ×ˢ univ) accuracy
  smooth_jet : ContDiffOn ℝ ∞ (movingJet d b v) I
  tracking : ∀ j ≤ k, ∀ t ∈ I,
    ‖iteratedDerivWithin j (movingJet d b v - target) I t‖ ≤ accuracy

def CanEmit {d : ℕ} (target : ℝ → FieldJet 3 d) (k : ℕ) (cost accuracy : ℝ) : Prop :=
  ∃ v b p f vort S X, IsEmittingFlow (Icc 0 1) target k cost accuracy v b p f vort S X

end

end OAI.MathematicalPhysics.Euler.WholeSpace
