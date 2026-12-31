module

public import OAI.Geometry.PlaneColoring.Pipes.Polish
public import OAI.Tactic.FiniteModel.Certificate

/-!
The patterns used to discard tickets in `Polish` are impossible.
-/

public section

namespace OAI.Geometry.PlaneColoring.Pipes.CertPolish

#verify_finite_model Polish.Rules => Polish.Query from "FiniteModel/PipePolish"

end OAI.Geometry.PlaneColoring.Pipes.CertPolish
