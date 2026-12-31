module

public import OAI.ArithmeticGeometry.Langlands.PairStair
import OAI.NumberTheory.Langlands.StairPair
import OAI.NumberTheory.Langlands.Panel.EvalClosure
import OAI.NumberTheory.Langlands.Panel.PanelBookProof

/-! Closure of the staircase support inequality. -/

open OAI.NumberTheory Langlands

public theorem OAI.ArithmeticGeometry.Langlands.pairStair : PairStair :=
  @provePairStair Panel.prefixAPI Panel.bookAPI
