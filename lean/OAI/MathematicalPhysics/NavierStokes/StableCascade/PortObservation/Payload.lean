module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload

/-!
# Read stage payload (IV)

Operation in the modeled solver giving adjustable port supplies k and j
from velocity readouts.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PortObservation
open Analysis.AsymptoticField RegularStages FrameRegistration

variable [Scale] [Params]

/-- Stage inputs:
`(((note, J), w), b, a)`.
Note and singular J from pose; w child warp (in child time);
b Main intrinsic report; a all other reports summed (in raw slot coordinates).
-/
abbrev Payload : VS :=
  ((Note ×ₚ Jet) ×ₚ Rate) ×ₚ CapsuleExposure.Fax ×ₚ CapsuleExposure.Fax

class Op where
  /-- Outgoing k (in child time), j (own time). -/
  send : Payload ⇝ Jet ×ₚ Jet

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
