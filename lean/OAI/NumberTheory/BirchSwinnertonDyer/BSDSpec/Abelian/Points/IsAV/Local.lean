module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Wind

/-! # Uniform first-order estimates for counts -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV

open Sonar

variable {K : Type} [Field K] [NumberField K] {A : Points K}

theorem log_error (h : A.IsAV) :
    ∃ C : ℝ, ∀ (v : FinitePrime K) (j : ℕ), 0 < j →
      ‖(q v : ℂ)^j * Real.log (A.normalized v j) + tones A.euler v j‖ ≤ C := by
  exact Sonar.Earth.log_error h

theorem count_error (h : A.IsAV) :
    ∃ C : ℝ, ∀ (v : FinitePrime K) (j : ℕ), 0 < j →
      ‖(q v : ℂ)^j * (1 - (A.normalized v j : ℂ)) - tones A.euler v j‖ ≤ C := by
  exact Sonar.Earth.count_error h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV
