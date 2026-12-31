module

public import OAI.NumberTheory.Langlands.ExplicitData.AnalyticDefs
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs

/-!
# Recurrence uniqueness principle

P1 theorem `uni:recurrence`. General interface with atomic and diffuse
discrepancy as in that theorem. For the specialized comparison by prime
weights, see `Uniqueness.UniquenessAPI`.
-/

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Explicit

/-- Diffuseness of limits, in smooth-test formulation.

If the atomic measures viewed around `y n → +∞` converge distributionally,
the limiting functional has no atoms (testing with shrinking bumps around
any single point). We use this with uniformly bounded variations on compact
sets. With that bound, distributional convergence implies vague convergence
by density, with a limit measure by Riesz; the hypothesis therefore means
that each vague limit along a sequence is diffuse, as in the manuscript. -/
def DiffuseLimits (α : ℝ → ℂ) : Prop :=
  ∀ (y : ℕ → ℝ), Tendsto y atTop atTop →
    ∀ (L : (ℝ → ℂ) → ℂ),
      (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        Tendsto (fun n ↦ ∑' x, α x * h (x - y n)) atTop (𝓝 (L h))) →
      ∀ (x₀ : ℝ) (h : ℕ → ℝ → ℂ),
        (∀ n, ContDiff ℝ ∞ (h n)) → (∀ n x, ‖h n x‖ ≤ 1) →
        (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, tsupport (h n) ⊆ Metric.ball x₀ r) →
        Tendsto (fun n ↦ L (h n)) atTop (𝓝 0)

/-- Discrepancy hypothesis for recurrence. Only positive times matter here. -/
structure HasDiscrepancy (R : (ℝ → ℂ) → ℂ) (α : ℝ → ℂ) : Prop where
  /-- Locally summable on the positive half-line. -/
  locally {K : Set ℝ} : IsCompact K → K ⊆ Ioi 0 → Summable (K.indicator α)
  /-- Bounded variation of translates on compacts. -/
  tail (r : ℝ) : 0 < r → ∃ C : ℝ, ∀ᶠ y in atTop,
    (∑' x, ‖(Metric.closedBall y r).indicator α x‖) ≤ C
  limits : DiffuseLimits α
  /-- The remainder is bounded by a diffuse measure with finite tails. -/
  diffuse :
    ∃ ν : Measure ℝ,
      (∀ x : ℝ, 0 < x → ν {x} = 0) ∧ (∀ x : ℝ, 0 < x → ν (Ici x) < ⊤) ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        tsupport h ⊆ Ioi 0 → ‖R h - ∑' x, α x * h x‖ ≤ ∫ x, ‖h x‖ ∂ν

/-- P1 recurrence principle: equality under the spectral, analytic and
discrepancy hypotheses. -/
class Recurrence : Prop where
  eq {E : (ℝ → ℂ) → ℂ} {D : ExplicitData} {α : ℝ → ℂ}
    (hs : IsSpectral E) (ha : D.IsAnalytic)
    (hd : HasDiscrepancy (fun h ↦ D.trace h - E h) α) :
    (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → D.trace h = E h) ∧
    ∀ x : ℝ, 0 < x → α x = 0

end OAI.NumberTheory.Langlands.Explicit
