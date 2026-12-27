module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Pre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge.Impl

/-! # The prime-square correction at early stage -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

open BSDSpec Abelian BSDSpec.Sonar BSD.Sonar
open Filter
open scoped Topology

variable {A : Points ℚ}

/-- Sharp-cutoff correction to o(1/y), given the prime-square logarithm
throughout the closed half-plane. -/
theorem sharp (ha : A.IsAV)
    (h : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => Complex.exp (-z * Real.log (q v)) *
          tones A.euler v 2 / (q v : ℂ)^2) (F z + A.tau * Complex.log z)) :
    Tendsto (fun y : ℝ =>
      let x := ∑ᶠ v : FinitePrime ℚ,
        if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0
      (y:ℂ) * ((x:ℂ) - stream q (tones A.euler) y - (A.tau:ℂ) / 2 * Real.log 2))
      atTop (𝓝 0) := by
  exact sharp_impl ha h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge
