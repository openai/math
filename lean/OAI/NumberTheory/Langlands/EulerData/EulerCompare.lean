module

public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
public import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.EulerAnalytic

/-!
# Uniqueness comparison criterion with Euler data
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


namespace EulerData

open Explicit
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}

lemma HasGrowth.explicit_bdd (hg : D.HasGrowth 0) : BddCoeffs D.explicit.coeff := by
  obtain ⟨n, hn⟩ := hg.card_bdd
  refine ⟨Module.finrank ℚ K * (n:ℝ), fun m ↦
    norm_rationalCoeffs_le m (by positivity) (fun r _ ↦ ?_)⟩
  have h : ‖D.coeff r‖ ≤ (D.roots r.1).card := by simpa using hg.norm_coeff_le r
  exact h.trans (by exact_mod_cast hn _)

lemma compare [Uniqueness] (hc : D.HasContinuation)
    {ε : ℂˣ} (he : D.HasFE ε) (ht : D.Tempered)
    {E : (ℝ → ℂ) → ℂ} {b : Nat.Primes × ℕ+ → ℂ}
    (spectral : IsSpectral E)
    (primes : HasPrimeCoeffs E b) (bdd : BddCoeffs b)
    (first : Summable (fun p ↦
      primeWeight (p,1) * (b (p,1) - D.explicit.coeff (p,1)))) :
    (∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → E h = D.trace h) ∧
    b = D.explicit.coeff := by
  have hμ : ∀ μ ∈ D.explicit.pos + D.explicit.neg, -(1/2) < μ.re := by
    simp only [explicit, add_zero]
    exact fun μ hm ↦ lt_of_lt_of_le (by norm_num) (ht.shifts_nonneg μ hm)
  obtain ⟨eq, eb⟩ := Uniqueness.compare spectral primes bdd
    (hc.explicit_isAnalytic he) hμ ht.growth.explicit_bdd first
  exact ⟨fun h hh hs ↦ (eq h hh hs).trans (D.explicit_trace hs), eb⟩

end EulerData
end OAI.NumberTheory.Langlands
