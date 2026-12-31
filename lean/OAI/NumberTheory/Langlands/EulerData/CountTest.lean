module

public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.NumberTheory.Langlands.EulerData.CountWeight
public import OAI.Analysis.Langlands.FourierDefs

/-!
# Counting tests

Bridge used both before integrality (on the field frequency measure,
P2) and on the integer multiplicities (P3 prop:uniform).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Complex
open scoped ContDiff

/-- Pole side of the trace formula. `b τ` is the pole multiplicity at `-iτ`. -/
def poleTerms (b : ℝ → ℕ) (h : ℝ → ℂ) : ℂ :=
  ∑' τ : ℝ, (b τ : ℂ) * (laplace h (-1/2 - I * τ) + laplace h (1/2 - I * τ))

/-- A guard for the local frequency count. -/
def CountTest : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {b : ℝ → ℕ},
    D.CountParams b → ∀ T : ℝ,
    ∃ h : ℝ → ℂ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ t, 0 ≤ (angFT h t).re) ∧
      (∀ t, |t - T| ≤ 1 → 1 ≤ (angFT h t).re) ∧
      ‖poleTerms b h - D.trace h‖ ≤ C * D.countWeight T

end OAI.NumberTheory.Langlands.EulerData
