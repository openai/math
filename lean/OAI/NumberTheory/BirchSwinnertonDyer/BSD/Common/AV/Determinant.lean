module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.DetProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (A : AV ℚ) [A.BlochSetup]

theorem component_mul_det :
    A.realComponents * |A.perG.det| =
      A.period * (2 * (A.blochMult : ℝ)) ^ A.rank * A.regulator := by
  exact BSD.P4.Periods.component_mul_det A

private theorem ne :
    (A.realComponents : ℝ) ≠ 0 ∧ |A.perG.det| ≠ 0 :=
  mul_ne_zero_iff.mp <| by
    have := A.period_pos; have := A.regulator_pos; have := A.blochMult_pos
    rw [component_mul_det]
    positivity

theorem abs_det_perG :
    |A.perG.det| = A.period / A.realComponents * (2 * (A.blochMult : ℝ)) ^ A.rank * A.regulator := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  rw [eq_div_iff A.ne.1, mul_comm]
  exact A.component_mul_det

theorem det_perG_ne_zero : A.perG.det ≠ 0 :=
  abs_ne_zero.mp A.ne.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
