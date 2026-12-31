module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Payload

/-!
# Atmosphere stages

The inputs include the Minus visibility and the Main return wall
(after visibility multiplier). The Minus weather and the writing
part of Main weather use velocity relative to their reference pulses;
the post-writing Main velocity is the actual ambient there.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField

open Analysis.AsymptoticField RegularStages

variable [Scale] [Params]

class StageMaps where
  minus : FrameRegistration.Jet ×ₚ VS.r ⇝ CapsuleExposure.Fog
  main : FrameRegistration.Feed ×ₚ Wall ⇝ CapsuleExposure.Sky ×ₚ WEnv

end AmbientField

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
