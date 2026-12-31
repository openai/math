module

public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

/-!
# Explicit formula: local side over the base field

Like `ExplicitData.trace`, but summing over prime powers of the field rather
than rational prime powers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (D : EulerData K)

/-- Positive-time prime term, centered at 1/2. -/
def primeTerm (h : ℝ → ℂ) (p : FinPlace K × ℕ+) : ℂ :=
  primeWeightK p * D.coeff p * h (primeTimeK p)

/-- Positive-time half (including origin). -/
def half (h : ℝ → ℂ) : ℂ :=
  (∑' p, D.primeTerm h p) - (Real.log D.conductor : ℂ) / 2 * h 0 +
    (D.shifts.map (fun μ ↦ archDist μ h)).sum

/-- Hermitian trace functional (local side; poles-positive convention). -/
def trace (h : ℝ → ℂ) : ℂ :=
  D.half h + conj (D.half (fun x ↦ conj (h (-x))))

end OAI.NumberTheory.Langlands.EulerData
