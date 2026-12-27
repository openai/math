module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Pre
import OAI.NumberTheory.BirchSwinnertonDyer.EdgeCurve


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
open Sonar

variable {K : Type} [Field K] [NumberField K]

@[expose] def EdgeLog (A : Points K) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
    ∀ z : ℂ, 0 < z.re →
      HasSum (fun v => Complex.exp (-z * Real.log (q v)) * tones A.euler v 2 / (q v : ℂ)^2)
        (F z + A.tau * Complex.log z)

theorem EdgeLog.squareLog {A : Points K} : A.EdgeLog → A.SquareLog := by
  rintro ⟨F,hf,h⟩
  refine ⟨F, hf.mono ?_, fun z hz => (h z hz).congr_fun ?_⟩
  · rintro z (hz | rfl)
    · exact hz.le
    exact (le_refl (0:ℝ))
  intro v
  by_cases hq : (q v : ℂ) = 0
  · have h2 : (2:ℂ) + z ≠ 0 := by
      apply ne_of_apply_ne Complex.re
      norm_num; linarith
    rw [hq, Complex.zero_cpow h2]; simp
  rw [Complex.cpow_add _ _ hq, Complex.cpow_ofNat, Complex.cpow_def_of_ne_zero hq,
    neg_mul, Complex.exp_neg, Complex.natCast_log, mul_comm z]
  ring

theorem IsAV.edgeLog {A : Points ℚ} (h : A.IsAV) (hd : A.dim = 1) : A.EdgeLog := by
  exact edgeLog_impl h hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points
