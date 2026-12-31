module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] CompleteLattice.toCompletePartialOrder LocallyConvexSpace.toPolynormableSpace

/-!
# Emission of harmonic jets from a single toroidal layer

A moving shell carries the force and vorticity outside the observation
ball. The velocity in the moving frame tracks the prescribed spatial
derivatives at the center, uniformly in time.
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

end

end OAI.MathematicalPhysics.Euler.WholeSpace

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section

/-- Taylor jets of vector fields at the origin in m dimensions. -/
abbrev FieldJet (m d : ℕ) := (i : Fin (d + 1)) →
  ContinuousMultilinearMap ℝ (fun _ : Fin i => EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin m))

/-- Take the first d derivatives together with the value. -/
def fieldJet {m : ℕ} (d : ℕ) (v : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    FieldJet m d :=
  fun i => iteratedFDeriv ℝ i v 0

/-- Such a jet comes from some harmonic potential near the origin. -/
inductive IsHarmonicGradientJet {m d : ℕ} (j : FieldJet m d) : Prop
  | of_potential (φ : EuclideanSpace ℝ (Fin m) → ℝ) (harmonic : InnerProductSpace.HarmonicAt φ 0)
      (represents : fieldJet d (gradient φ) = j)

end

end OAI.Analysis.Harmonic

namespace OAI.Geometry.Euclidean

@[expose] public noncomputable section

open Set
open scoped ContDiff

/-- The points at distance between 1 and 2 from the horizontal circle of radius 4. -/
def toroidalShell : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) - 4) ^ 2 + (x 2) ^ 2 ∈ Icc 1 4}

/-- The parametrization is a smooth embedding on a neighborhood of the shell. -/
def IsToroidalShell (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (F : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ toroidalShell ⊆ U ∧ S = F '' toroidalShell ∧
    ContDiffOn ℝ ∞ F U ∧ InjOn F U ∧
    ∀ x ∈ U, Function.Injective (fderiv ℝ F x)

end

end OAI.Geometry.Euclidean

namespace OAI.Analysis.Calculus

@[expose] public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Bound all derivatives up to order k, including values. -/
def HasCkBoundOn (k : ℕ) (f : E → F) (S : Set E) (C : ℝ) : Prop :=
  ∀ x ∈ S, ContDiffAt ℝ k f x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C

end

end OAI.Analysis.Calculus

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

namespace OAI.MathematicalPhysics.Euler.WholeSpace

public section

open Set Filter Analysis.Harmonic
open scoped ContDiff

/-- Track a varying target with one toroidal layer. Each fixed time derivative
may grow like n^η. The exponents η and C k are independent of degree and accuracy. -/
theorem emit_harmonic_jets :
    let I := Icc (0 : ℝ) 1
    ∃ (η : ℝ) (C : ℕ → ℝ), 0 < η ∧
      ∀ (d : ℕ) (p : ℕ → ℝ → FieldJet 3 d), (∀ n, ContDiffOn ℝ ∞ (p n) I) →
        (∀ n t, t ∈ I → IsHarmonicGradientJet (p n t)) →
        (∀ j, ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, ∀ t ∈ I,
          ‖iteratedDerivWithin j (p n) I t‖ ≤ c * (n : ℝ) ^ η) →
        ∀ (A : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop,
          CanEmit (p n) k ((n : ℝ) ^ (C k)) ((n : ℝ) ^ (-A)) := by
  sorry

end

end OAI.MathematicalPhysics.Euler.WholeSpace
