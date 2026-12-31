module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Criterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveMinimize.MinAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Supplies
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Firing
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSolarGrouping.SolarRestrictionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.EN.ReplicationClosure
import OAI.NumberTheory.Langlands.EN.RepSwapClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentAPI.DescentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI

/-! # Same activation as `SelectionBundle` for the criterion supplement

We repeat the short closure here to avoid triggering rebuilds.
As there, assuming Descent, Qeval, Minimize. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith

theorem criterion [HaveMinimize] [DescentAPI] [QevalAPI] : Criterion := by
  have := EvalRank.proved
  have := EvalExtreme.proved
  have := LMS.jTheory.{0}
  have := LMS.dichotomyAPI.{0}
  have := EN.replicationResults
  have := EN.repSwapResults
  have := haveGroupingKit
  have := HaveSolarGrouping.proved
  have := HaveTiltTrick.proved
  have := BaseDescentAPI.proved
  have : Equipment := @Equipment.mk LMS.centerAPI inferInstance
  exact criterion_of_firing (stock_of_inputs LMS.convolutionAPI)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
