module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Cast
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.ScanSquares

/-! # Correction to the sharp Euler logarithm -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV

open Sonar BSD.Sonar

theorem correction {K : Type} [Field K] [NumberField K] {A : Points K} (h : A.IsAV) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      let x := ∑ᶠ v : FinitePrime K,
        if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0
      ‖(x : ℂ) - stream q (tones A.euler) y - (A.tau : ℂ) / 2 * Real.log 2‖ ≤
        C * Real.exp (-η*y) := by
  exact Sonar.Earth.corrected h (Trace.Moment.squares A h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV
