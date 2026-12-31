module

public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.Analysis.Langlands.FourierDefs

/-!
# Spectrum hypothesis for P3 §§5–7

This is the input from the dynamical side, namely P3 (ana:count), (ana:trace).
Local bounds on Euler data are kept separate (`EulerData.Tempered`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Complex
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K]

/-- Degree one multiplicities `m t` at `1/2+it`. Degree zero and two multiplicities
`b τ` at `-iτ` and `1-iτ`, respectively. -/
structure HasSpectrum (D : EulerData K) (m b : ℝ → ℕ) : Prop where
  b_finite : (Function.support b).Finite
  m_count : ∃ C : ℝ, ∀ T : ℝ, ∀ s : Finset ℝ, (∀ t ∈ s, |t - T| ≤ 1) →
    (∑ t ∈ s, (m t : ℝ)) ≤ C * Real.log (2 + |T|)
  trace : ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    D.trace h =
      (∑' τ : ℝ, (b τ : ℂ) * (laplace h (-1/2 - I * τ) + laplace h (1/2 - I * τ))) -
      ∑' t : ℝ, (m t : ℂ) * angFT h t

/-- Divisor prediction. -/
def signedSpectrum (m b : ℝ → ℕ) (s : ℂ) : ℤ :=
  if s.re = 1/2 then m s.im
  else if s.re = 0 ∨ s.re = 1 then -(b (-s.im) : ℤ) else 0

end OAI.NumberTheory.Langlands.EulerData
