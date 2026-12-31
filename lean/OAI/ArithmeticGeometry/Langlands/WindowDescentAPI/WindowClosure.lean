module

public import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowDescent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CommonProof
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure

/-! Closure for WindowDescentAPI. -/

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open ArithmeticIntersections Arith

attribute [local instance]
  rankQuotients
  descentAPI
  BaseDescentAPI.proved
  DiagonalAPI.proved
  LimitsAPI.proved

public theorem WindowDescentAPI.proved : WindowDescentAPI := by
  refine ⟨fun B _ => B.descentScope.commonSpectators, fun B _ => ?_⟩
  have := DescentAPI.scales B.descentScope
  exact descendsWindows B.descentScope.commonSpectators
    (DescentAPI.forms B.descentScope).windowExact

end OAI.ArithmeticGeometry.Langlands
