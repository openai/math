module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Main

open Set Analysis.AsymptoticField StableCascade BufferedCylinder Cadence WindingPlacement
open scoped FastCol

variable [Scale] [Params]

/-- The early pulse, after landing, begins with the downbeat.
Exhibits a remainder to realize later. -/
class Downbeat.Carries [Downbeat] [NominalLaunch.Main] [BufferedCylinder.Day] : Prop where
  before_launch : mark ≤ Day.launch
  remaining : ∃ w, TwoRegionControl.Active mark Day.launch w (TwoRegionControl.e 212) ∧
    EqOn NominalLaunch.Main.pulse (brief + w) (Ici 0.130)

variable [Day] [Hall] [Encore] [Act]

class Downbeat.Stamp [Downbeat] : Prop where
  mark_eq : mark = t2.gate nodeF

variable [NominalLaunch.Main]

class Phrasing : Prop where
  duet : EqOn NominalLaunch.Main.pulse t2.whole.cmd (Icc t2.launch neck)
  duet_collars : EqOn NominalLaunch.Main.pulse t2.whole.cmd
    (LaunchDepth.Track.path t2 0 ∩ (LaunchDepth.Track.early t2))
  finale {t} : ‖t - Day.launch‖ < Cadence.collar → NominalLaunch.Main.pulse t = 0

class EncorePart [Interlude] : Prop where
  neck_eq : EqOn NominalLaunch.Main.pulse reel.cmd (Icc neck Day.launch)
  neck_collars : EqOn NominalLaunch.Main.pulse reel.cmd (thicken neckT (Icc neck Day.launch))

end StableCascade.Main

end

end OAI.MathematicalPhysics.NavierStokes
