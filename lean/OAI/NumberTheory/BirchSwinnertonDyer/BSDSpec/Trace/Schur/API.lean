module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str.Impl

/-! # String formula, rationality and weight bound -/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur

/-- Spectrum on t-invariants in any word: algebraic integers, weights
in the expected range and rationality. Moreover unique given just Q,
the recipe and degree, and the spectra on t-invariants of letters.
Uses strings for the nilpotent logarithm of t, which shifts weights
by −2, to recover the spectrum on invariants from the full one. -/
theorem strings {G ι : Type} [Group G]
    {r : Recipe ι} {d Q : ℕ} {F : G} {K : ι → Multiset ℂ} {Λ : Multiset ℂ}
    (hq : 1 < Q) (h : StringInput r d Q F K Λ) :
    Weights Q d Λ ∧ RationalSpectrum Λ ∧
      ∀ {G' : Type} [Group G'] {F' : G'} (Λ' : Multiset ℂ),
        StringInput r d Q F' K Λ' → Λ = Λ' := by
  exact Str.strings hq h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
