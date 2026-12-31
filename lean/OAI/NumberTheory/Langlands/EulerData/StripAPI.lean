module

public import OAI.NumberTheory.Langlands.EulerData.RegularizationAPI

/-!
# Open-strip theorem

P3 (ana:strip), (ana:ordinatetheorem). All spectra here are uncentered.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open scoped ComplexConjugate ContDiff

variable {K : Type} [Field K] [NumberField K]

/-- Spectrum with signs, given degree-one multiplicities in the strip. -/
def stripSigned (m : ℂ → ℕ) (b : ℝ → ℕ) (z : ℂ) : ℤ :=
  m z - (if z.re = 0 ∨ z.re = 1 then b (-z.im) else 0 : ℤ)

/-- The strip variant of `HasSpectrum`. Instead of the unit interval count
it suffices to assume exponent of convergence at most one. The trace identity
is bundled as sum and summability. -/
structure HasStripSpectrum (D : EulerData K) (m : ℂ → ℕ) (b : ℝ → ℕ) : Prop where
  b_finite : (Function.support b).Finite
  strip (z : ℂ) : m z ≠ 0 → 0 < z.re ∧ z.re < 1
  symmetry (z : ℂ) : m (1 - conj z) = m z
  count : MerUnits.GoodCount (fun z ↦ (m z : ℤ))
  trace (h : ℝ → ℂ) : ContDiff ℝ ∞ h → HasCompactSupport h →
    HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace h (z - 1/2)) (-D.trace h)

/-- Strip analytic theorem. -/
def StripAnalyticTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b},
    D.Tempered → D.HasStripSpectrum m b → D.AnalyticLaw (stripSigned m b)

/-- Strip determinant and eta theorem, including the critical-line extension
of eta to all of ℂ. -/
def StripDeterminantEtaTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b},
    D.Tempered → D.HasStripSpectrum m b →
    D.DeterminantLaw m id b ∧
    D.EtaLaw m Complex.im (m (1/2)) {u | -1 < u.re} ∧
    ((∀ z, m z ≠ 0 → z.re = 1/2) → D.EtaLaw m Complex.im (m (1/2)) Set.univ)

end OAI.NumberTheory.Langlands.EulerData
