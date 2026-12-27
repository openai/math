module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Edges

/-!
# Prime-square correction (sharp cutoff)
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

theorem squares (A : Points K) (hA : A.IsAV) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      ‖(∑ᶠ v : FinitePrime K,
          if y < (q v : ℝ) ∧ (q v : ℝ) ≤ x then tones A.euler v 2 / (q v : ℂ)^2 else 0)
        + (A.tau : ℂ) * Real.log (Real.log x / Real.log y)‖ ≤ C * y ^ (-η) := by
  exact squares_proof A hA

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
