module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Settlement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.StationBuild
import OAI.NumberTheory.Langlands.LMS.Close
import OAI.NumberTheory.Langlands.LMS.CloseShadow
import OAI.NumberTheory.Langlands.LMS.CloseTits
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.LMS.ResizeExists
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.TitsClosure
import OAI.NumberTheory.Langlands.LMS.Rel

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

attribute [local instance]
  LMS.vLimitTheory LMS.resizeTheory LMS.titsTheory LMS.jTheory LMS.relTheory

theorem settlement : Settlement := by
  constructor
  · intro I C _ _ P h L _
    exact loaded_station P L h
  · intro I _ _ C _ _ P L _ S
    exact S.good

theorem nodeAPI : NodeAPI := by
  exact @Settlement.api settlement

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
