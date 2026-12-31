module

public import OAI.NumberTheory.Langlands.EN.Adapted
import OAI.NumberTheory.Langlands.EN.ActionProof
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure

/-! Closing the adapted action block. -/

namespace OAI.NumberTheory.Langlands.EN

public theorem liftActionAPI : LiftActionAPI :=
  @liftAction_of Rack.deleteAPI Rack.markGeoAPI Rack.rayLift

end OAI.NumberTheory.Langlands.EN
