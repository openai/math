module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.ConstLaw
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Slope law of a neutral factor -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open MeasureTheory
open scoped ENNReal

variable {R : Arith}

theorem Neutral.slope_eq [Coherent R] {A : R.Bundle} (ha : A.Neutral) :
    A.slope = A.rank.toNNReal • Measure.dirac 0 := by
  have hd : A.degree.Neutral :=
    ⟨ha.nonpos, show A.d ⊤ = 0 by rw [d_top, ha.deg, EReal.coe_zero]⟩
  unfold slope hn
  rw [hd.hn_eq_zero, Score.law_zero, Sb.rk_top]; rfl

variable (A B : R.Bundle)

private theorem Neutral.conv [Coherent R] {A : R.Bundle} (ha : A.Neutral) :
    A.slope ∗ B.slope = A.rank.toNNReal • B.slope := by
  rw [ha.slope_eq]
  change ((A.rank.toNNReal : ℝ≥0∞) • _) ∗ _ = _
  rw [Measure.conv_smul_left, Measure.dirac_zero_conv]; rfl

variable [Compatible R]

theorem slope_tensor_left_neutral (ha : A.Neutral) :
    (A.tensor B).slope = A.rank.toNNReal • B.slope :=
  (Compatible.convolution A B).trans (ha.conv B)

theorem slope_tensor_right_neutral (hb : B.Neutral) :
    (A.tensor B).slope = B.rank.toNNReal • A.slope := by
  rw [Compatible.convolution, Measure.conv_comm]
  exact hb.conv A

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
