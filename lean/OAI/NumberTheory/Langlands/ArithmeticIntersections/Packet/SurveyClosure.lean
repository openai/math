module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.PollPick
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CanPoll.PollCov
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.PollAccess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuIndisc

/-!
# Survey closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem surveyTheory : SurveyTheory := by
  constructor
  intro G _ _ _ _ _ _ _ _ ι _ _ _ _ _ S T w d
  have p := T.canPoll w
  exact p.survey p.covariant (Slots.menuIndisc d)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
