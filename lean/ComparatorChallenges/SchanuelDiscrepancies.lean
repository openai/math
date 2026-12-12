module

public import Mathlib

public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open KaehlerDifferential

/-- The difference between the differential of `z` and the logarithmic differential of
`Complex.exp z`. -/
@[expose] noncomputable def discrepancy (z : ℂ) : Ω[ℂ⁄ℚ] :=
  D ℚ ℂ z - (Complex.exp z)⁻¹ • D ℚ ℂ (Complex.exp z)

/-- The discrepancies of a finite tuple span a complex space of dimension
equal to the rational rank of the tuple. -/
theorem finrank_span_discrepancy (ι : Type) [Finite ι] (z : ι → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (discrepancy ∘ z))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range z)) := by
  sorry

/-- One rational field derivation realizes the given additive map as its
exponential discrepancy on all complex numbers. -/
theorem exists_derivation_discrepancy_eq (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ, δ z - δ (Complex.exp z) / Complex.exp z = f z := by
  sorry

end OAI.NumberTheory.Transcendence.Schanuel
