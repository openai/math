module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Base
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery

/-!
# Cheap ideal propagator through early observation

Paper IV GJ and GX: removing translation ambiguity uses a matrix
propagator of the velocity gradient. Here the version obtained cheaply
from the **ideal** nominal pulse; in particular this version can be used
inside tests with low oscillation through the early observation interval.
Registration itself will use the exact gradient.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration.Anchor

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] [Anchor] [NominalLaunch.Main] [HarmonicTransfer.BufferedCylinder.Signal]

structure Shadow (F G : 𝓡 → AsymptoticMatrix3) : Prop where
  left : Regular F
  right : Regular G
  left_jet (t) : JetBound cheap F t (HarmonicTransfer.TwoRegionControl.e 207)
  right_jet (t) : JetBound cheap G t (HarmonicTransfer.TwoRegionControl.e 207)
  inv (t) : F t * G t = 1
  dark : EqOn F (fun _ => 1) (Icc 0.102 0.12)
  ode : ∀ t ∈ dawn, dirDerivWithin univ 1 F t =
    jacobianWithin univ (VJet.ceval (NominalLaunch.ideal t)) (p t) * F t

class Foreshadow : Prop where
  shadow : ∃ F G, Shadow F G
  reg : Regular NominalLaunch.ideal
  jet (t) : JetBound cheap NominalLaunch.ideal t (HarmonicTransfer.TwoRegionControl.e 207)

end StableCascade.FrameRegistration.Anchor

end

end OAI.MathematicalPhysics.NavierStokes
