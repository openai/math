module

public import OAI.NumberTheory.Langlands.EulerData.Clear
import OAI.NumberTheory.Langlands.EulerData.Continuation
import OAI.Analysis.Langlands.HadamardClosure

/-!
# Growth assertion for the positive-trace variant
-/

public section

namespace OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum

open Analysis.Langlands

open MerUnits

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}

/-- Continuation, divisor and order ≤ 1 after clearing, from positive time. -/
theorem divisor (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered) :
    D.HasContinuation ∧ D.completedCentered.ord = stripSigned m b ∧
      (pairPoly sp.b_finite 1 * D.completedCentered).EntireOrderOne := by
  obtain ⟨hc,ho,hq⟩ := sp.completion hD
  refine ⟨hc, ?_, ?_⟩
  · ext s
    rw [ord_completedCentered, ho]
  · let : Hadamard := hadamard
    apply Hadamard.entireOrderOne ((pairPoly_entire ..).quotOrderOne.mul
      (D.quotOrderOne_completedCentered_iff.mpr hq))
    intro s
    rw [ord_mul, ord_completedCentered, ho, ord_pairPoly, stripSigned_eq]
    omega

end OAI.NumberTheory.Langlands.EulerData.HasPositiveSpectrum
