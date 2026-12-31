module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BudTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visibility
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Harvest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure

/-!
# Closure of budding theory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem budTheory [Zoom] [ZoomGeometry] [SurveyTheory] [Visibility] : BudTheory := by
  constructor
  intro G _ _ _ _ _ _ _ _ S T h w d
  let := replayer S 1
  intro i p q X Y k r t
  exact Slots.Summer.bud (T.summer h w d)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
