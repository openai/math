module

public import Mathlib

/-! # The p-adic Schanuel theorem -/

@[expose] public section

/-- The radius of convergence of the p-adic exponential. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

/-- Rational rank of a finite tuple. -/
noncomputable def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- `ω(z)`, discrepancy of the universal derivation. -/
noncomputable def discrepancy {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (z : K) : Ω[K⁄ℚ] :=
  (exp z)⁻¹ • D ℚ K (exp z) - D ℚ K z

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])

/-- The transcendence degree bound on the p-adic exponential disk. -/
theorem trdeg_ge_rationalRank (hz : ∀ i, ‖z i‖ < expRadius p) :
    (rationalRank z : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (exp ∘ z))) := by
  sorry

/-- The dimension of the span of the discrepancies is the rational rank of the tuple. -/
theorem finrank_span_discrepancy (hz : ∀ i, ‖z i‖ < expRadius p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (discrepancy ∘ z))) = rationalRank z := by
  sorry

end OAI.NumberTheory.Transcendence.PadicSchanuel
