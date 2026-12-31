module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.Schema
public import OAI.Tactic.FiniteModel.Certificate

/-!
The nine impossible configurations in the parity classification are excluded.
-/

public section

namespace OAI.Geometry.PlaneColoring.Parity.Verified

#finite_model_setup Circuit.Rules => Circuit.Query from "FiniteModel/Parity"

end OAI.Geometry.PlaneColoring.Parity.Verified
