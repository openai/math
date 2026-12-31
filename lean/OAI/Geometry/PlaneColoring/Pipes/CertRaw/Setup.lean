module

public import OAI.Geometry.PlaneColoring.Pipes.Raw
public import OAI.Tactic.FiniteModel.Certificate

/-!
The raw ticket table is exhaustive. See `Raw.ticket_in` for the interpretation of this query.
-/

public section

namespace OAI.Geometry.PlaneColoring.Pipes.CertRaw

#finite_model_setup Raw.Rules => Raw.Query from "FiniteModel/PipeRaw"

end OAI.Geometry.PlaneColoring.Pipes.CertRaw
