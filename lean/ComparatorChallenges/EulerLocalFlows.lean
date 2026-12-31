module

public import Mathlib

-- Match the instances selected by the solution's narrower Mathlib imports.
attribute [-instance] CompleteLattice.toCompletePartialOrder

/-!
# Prescribed local flows for forced Euler on ℝ³

The force and the vorticity stay in a common compact set outside the
observation balls throughout the time interval.
-/

namespace OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

/-- Euclidean space of a given dimension, real by default. -/
abbrev V (d : ℕ) (𝕜 : Type := ℝ) := EuclideanSpace 𝕜 (Fin d)

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- Standard basis vector. -/
def unitVec (i : Fin d) : V d 𝕜 := EuclideanSpace.single i 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partialDeriv (i : Fin d) (f : V d → E) (x : V d) : E :=
  fderiv ℝ f x (unitVec i)

/-- The first index gives the outermost derivative. -/
def iteratedPartialDeriv (is : List (Fin d)) (f : V d → E) : V d → E :=
  is.foldr partialDeriv f

end

end OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Sobolev

@[expose] public noncomputable section

open MeasureTheory VectorCalculus
open scoped ENNReal

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Includes the term with no derivatives, so this is inhomogeneous. -/
def orderedL2Norm (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → E) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (k + 1), ∑ is : Fin n → Fin d,
    eLpNorm' (iteratedPartialDeriv (List.ofFn is) f) 2 volume

end

end OAI.Analysis.Sobolev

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

namespace OAI.MathematicalPhysics.Euler.WholeSpace

public section

open Set MeasureTheory Analysis.Sobolev
open scoped ContDiff Laplacian

/-- Prescribe harmonic velocity histories exactly on disjoint balls.
Only the force is required to be small. It and the vorticity are
supported in a common compact set outside the balls. -/
theorem prescribed_local_flows {m : ℕ} (a : Fin m → Space) (r : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise fun i j => Disjoint (Metric.closedBall (a i) (r i))
      (Metric.closedBall (a j) (r j)))
    (h : Fin m → ℝ → Space → ℝ)
    (hh : ∀ i, ∃ U : Set Space, IsOpen U ∧ Metric.closedBall (a i) (r i) ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry (h i)) (Icc 0 1 ×ˢ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, Δ (h i t) x = 0)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u p f, IsForcedFlowOn (Icc 0 1) u p f ∧
      (⨆ t ∈ Icc (0 : ℝ) 1, eLpNorm' (u t) 2 volume) < ⊤ ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (a i) (r i),
        u t x = gradient (h i t) x) ∧
      (∃ S, IsCompact S ∧ (∀ i, Disjoint S (Metric.closedBall (a i) (r i))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ S,
          (fderiv ℝ (u t) x).toLinearMap.IsSymmetric ∧ f t x = 0) ∧
      (⨆ t ∈ Icc (0 : ℝ) 1, ⨆ j ≤ k,
        orderedL2Norm k (fun x => iteratedDeriv j (f · x) t)) < ENNReal.ofReal ε := by
  sorry

end

end OAI.MathematicalPhysics.Euler.WholeSpace
