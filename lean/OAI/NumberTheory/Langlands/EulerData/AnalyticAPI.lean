module

public import OAI.NumberTheory.Langlands.EulerData.Spectrum
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.NumberTheory.Langlands.MerVertical

/-!
# Analytic continuation theorem of P3 §§5–6

An input/output interface allowing users of this theorem to develop independently
of its proof. See also the determinant and eta theorems, which will use the same
spectrum hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EulerData

variable {K : Type} [Field K] [NumberField K]

/-- Analytic conclusions with specified divisor, for the completion. The two
completions differ by a nonzero real constant; we state some conclusions for both. -/
structure AnalyticLaw (D : EulerData K) (d : ℂ → ℤ) : Prop where
  continuation : D.HasContinuation
  ord : D.completed.ord = d
  ord_centered : D.completedCentered.ord = d
  fe : ∃ ε, D.HasFE ε
  order : D.completed.QuotOrderOne
  order_centered : D.completedCentered.QuotOrderOne
  cleared_centered : ∀ Q : MerUnits, Q.EntireOrderOne → (∀ s, 0 ≤ Q.ord s + d s) →
    (Q * D.completedCentered).EntireOrderOne
  vertical : Mer.IsVerticalPoly D.L

/-- P3 (ana:divisor), (ana:reflection), (ana:vertical) from the trace formula
and spectral count bound. -/
def SpectralAnalyticTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b : ℝ → ℕ},
    D.Tempered → D.HasSpectrum m b → D.AnalyticLaw (signedSpectrum m b)

end OAI.NumberTheory.Langlands.EulerData
