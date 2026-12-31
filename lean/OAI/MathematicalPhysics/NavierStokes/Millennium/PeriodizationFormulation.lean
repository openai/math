module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.Formulation

/-! # Classical finite-time blowup of the literal sum of translates -/

open ContDiff Set InnerProductSpace
open scoped Laplacian

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-! ## Exact periodization on large tori -/

/-- The period vector Ln, for an integer triple n. -/
def periodVector (L : ℝ) (n : Fin 3 → ℤ) : ℝ^3 :=
  WithLp.toLp 2 fun i => (n i : ℝ) * L

/-- Sum the translates of a over the period lattice. -/
def cubicPeriodization (L : ℝ) (a : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ∑' n : Fin 3 → ℤ, a (x - periodVector L n)

/-- Period L in each spatial coordinate. -/
def HasCoordinatePeriod {α : Type*} (L : ℝ) (f : ℝ^3 → α) : Prop :=
  ∀ x i, f (x + EuclideanSpace.single i L) = f x

/-- The classical unforced equations on [0, T), with joint continuity
of the velocity up to its initial value and smoothness at positive times. -/
structure ClassicalPeriodicFlow (ν L T : ℝ) (u₀ : ℝ^3 → ℝ^3)
    (v : ℝ → ℝ^3 → ℝ^3) (p : ℝ → ℝ^3 → ℝ) : Prop where
  init : v 0 = u₀
  continuous : ContinuousOn (↿v) (Ico 0 T ×ˢ univ)
  smooth : ContDiffOn ℝ ∞ (↿v) (Ioo 0 T ×ˢ univ)
  smooth_pressure : ContDiffOn ℝ ∞ (↿p) (Ioo 0 T ×ˢ univ)
  periodic : ∀ t ∈ Ico 0 T, HasCoordinatePeriod L (v t)
  periodic_pressure : ∀ t ∈ Ioo 0 T, HasCoordinatePeriod L (p t)
  divergence_free : ∀ t ∈ Ioo 0 T, ∀ x, divergence (v t) x = 0
  equation : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun s => v s x) t + fderiv ℝ (v t) x (v t x) = ν • Δ (v t) x - gradient (p t) x

/-- Existence, blowup rate inside the period cell, and maximality and
uniqueness of the velocity in the classical class. -/
structure ClassicalPeriodicBlowup (ν L M b : ℝ) (u₀ : ℝ^3 → ℝ^3) : Prop where
  initial : InitialVelocityCondition u₀
  periodic : HasCoordinatePeriod L u₀
  evolution : ∃ T ∈ Ioc 0 M, ∃ v p, ClassicalPeriodicFlow ν L T u₀ v p ∧
    (∀ t ∈ Ioo 0 T, ∃ x, (∀ i, |x i| ≤ L / 2) ∧ b ≤ √(T - t) * ‖v t x‖) ∧
    ∀ S u q, ClassicalPeriodicFlow ν L S u₀ u q → S ≤ T ∧ EqOn u v (Ico 0 S)

end OAI.MathematicalPhysics.NavierStokes.Millennium
