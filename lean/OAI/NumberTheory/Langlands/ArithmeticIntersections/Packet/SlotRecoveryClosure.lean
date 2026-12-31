module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TinyAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visibility
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Harvest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure

/-!
# Closure of qualitative slot recovery
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem slotRecovery [Zoom] [ZoomGeometry] [SurveyTheory] [Visibility] : SlotRecovery := by
  constructor
  intro G _ _ _ _ _ _ _ _ S T d sat j p q sep X hd he x l r cost
  let := replayer S 1
  exact (T.forum.summer sat.sat T.strong.weak d j).recover sep hd he l r cost

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
