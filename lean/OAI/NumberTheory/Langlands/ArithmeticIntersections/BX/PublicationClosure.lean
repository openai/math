module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Release
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.LampProof
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MeterClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure

/-! # Joint Jensen release -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

theorem release [HaveSun] {B : Base} [B.Valid]
    {T : PlaceTower} {C : GField → ℝ} {u : Basis} {P : Edition B T C u}
    (hP : P.Valid) (d : ∀ o, (P.ordinary o).Plus) : P.Release := by
  have := Digit.api
  have := haveGroupingKit
  have := EvalRank.proved
  have := EvalExtreme.proved
  have := LMS.dichotomyAPI.{0}
  have := Meters.fullLightsAPI
  exact hP.release d LMS.convolutionAPI

theorem publication [Arith.HaveSun] : Publication := by
  have := Digit.api
  have := haveGroupingKit
  have := EvalRank.proved
  have := EvalExtreme.proved
  have := LMS.dichotomyAPI.{0}
  have := Meters.fullLightsAPI
  exact theoryPlus.publication LMS.convolutionAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
