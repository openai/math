module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Weighted.SonarWeighted
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Cast

/-! # Count products and correction, parametrically -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

open Abelian Sonar

variable {K : Type} [Field K] [NumberField K]

/-- Prime-square logarithm continues after removing τ log. -/
@[expose] def Abelian.Points.SquareLog (A : Points K) : Prop :=
  ∃ H : ℂ → ℂ,
    AnalyticOnNhd ℂ H {s | 0 < s.re ∨ s = 0} ∧
    ∀ s : ℂ, 0 < s.re →
      HasSum (fun v => tones A.euler v 2 / (q v : ℂ)^(2 + s))
        (H s + A.tau * Complex.log s)

variable {A : Points K}

namespace Sonar.Weighted

theorem criterion_two (h : A.IsAV) : Criterion A (two A) 0 := by
  exact Earth.criterion h Earth.cap_past (Earth.correct_two h)

theorem criterion_ordinary (h : A.IsAV) (hs : A.SquareLog) :
    Criterion A (ordinary A) ((A.tau : ℝ) / 2 * Real.log 2) := by
  exact Earth.criterion h (Set.Subset.refl _) (Earth.correct_one_cap h hs)

theorem result_two (h : A.IsAV) (hp : 0 < A.B) (hl : A.euler.HasLeading A.rank A.B) :
    Result A (two A) 0 := by
  exact Earth.result h Earth.cap_past (Earth.correct_two h) hp hl

theorem result_ordinary (h : A.IsAV) (hs : A.SquareLog)
    (hp : 0 < A.B) (hl : A.euler.HasLeading A.rank A.B) :
    Result A (ordinary A) ((A.tau : ℝ) / 2 * Real.log 2) := by
  exact Earth.result h (Set.Subset.refl _) (Earth.correct_one_cap h hs) hp hl

end Sonar.Weighted

open BSD.Sonar

theorem Abelian.Points.IsAV.stream_approx (h : A.IsAV) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      let x := ∑ᶠ v : FinitePrime K,
        if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0
      let b := ∑ᶠ v : FinitePrime K,
        if Real.exp (y/2) < (q v : ℝ) ∧ (q v : ℝ) ≤ Real.exp y
        then tones A.euler v 2 / (q v : ℂ)^2 else 0
      ‖(x : ℂ) - stream q (tones A.euler) y + b / 2‖ ≤ C * Real.exp (-η*y) := by
  exact Sonar.Earth.sharp_approx h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
