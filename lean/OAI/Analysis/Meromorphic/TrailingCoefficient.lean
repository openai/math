module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import OAI.Analysis.Analytic.IteratedDeriv

/-!
# The first nonzero Taylor coefficient
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Meromorphic

open Filter
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {x : 𝕜} {n : ℕ}

/-- The Taylor and Laurent descriptions give the same first nonzero coefficient. -/
theorem iteratedDeriv_eq_factorial_smul_trailingCoeff {f : 𝕜 → E} (hf : AnalyticAt 𝕜 f x)
    (hn : analyticOrderAt f x = n) :
    iteratedDeriv n f x = (n.factorial : 𝕜) • meromorphicTrailingCoeffAt f x := by
  obtain ⟨g, hg, h₀, h⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := n) h₀
    (by simpa only [EventuallyEq, zpow_natCast] using h.filter_mono nhdsWithin_le_nhds)]
  exact Analytic.iteratedDeriv_eq_factorial_smul hg h

theorem trailingCoeff_eq_iteratedDeriv_div_factorial [CharZero 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f x) (hn : analyticOrderAt f x = n) :
    meromorphicTrailingCoeffAt f x = iteratedDeriv n f x / n.factorial := by
  rw [iteratedDeriv_eq_factorial_smul_trailingCoeff hf hn, smul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Cancel the zero of a meromorphic function to recover the leading
coefficient as a limit on a punctured neighborhood. -/
theorem tendsto_div_pow_of_meromorphicOrderAt {f : 𝕜 → 𝕜} (hf : MeromorphicAt f x)
    (hn : meromorphicOrderAt f x = n) :
    Tendsto (fun z ↦ f z / (z - x) ^ n) (𝓝[≠] x) (𝓝 (meromorphicTrailingCoeffAt f x)) := by
  refine hf.tendsto_nhds_meromorphicTrailingCoeffAt.congr fun z ↦ ?_
  simp only [hn, WithTop.untop₀_natCast, Pi.smul_apply', Pi.inv_apply, Pi.pow_apply, zpow_neg,
    zpow_natCast, smul_eq_mul, div_eq_inv_mul]

end OAI.Analysis.Meromorphic
