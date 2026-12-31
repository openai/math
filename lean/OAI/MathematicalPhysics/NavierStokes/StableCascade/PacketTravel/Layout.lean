module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Input


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PacketTravel

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Set Metric
open scoped FastCol

variable [Scale] [p : Params]

/-- Spatial width in slot units. -/
abbrev spanW (a : ℝ) : 𝓡 := rSide * width a

def recipient : AsymptoticVector3 := Pi.single 0 (spanW 0.80)

/-- Length L through donation. -/
abbrev gift : 𝓡 := 8 * spanW 0.82

def donor : AsymptoticVector3 := recipient - Pi.single 0 gift

def subreserve : AsymptoticVector3 := recipient + Pi.single 1 (spanW 0.82)

/-- Departure of Side. -/
def sideStart (Q : 𝓡) (i : Fin 3) (s : AsymptoticVector3) : AsymptoticVector3 :=
  recipient + rSide • loadAt Q i s

/-- Arrival of Side. -/
def sideFinish (Q : 𝓡) (i : Fin 3) (s : AsymptoticVector3) : AsymptoticVector3 :=
  donor + rSide • unpackAt Q i s

/-- Small shift for grid alignment of ToMain room. -/
class Offset where
  vec : AsymptoticVector3

class SmallOffset [Offset] : Prop where
  bound : ‖Offset.vec‖ ≤ 1

/-- Offset of ToMain at departure; add this to the desired landing position. -/
def cabinShift [Offset] : AsymptoticVector3 :=
  recipient - Pi.single 2 (spanW 0.91) + Offset.vec

end StableCascade.PacketTravel

end

end OAI.MathematicalPhysics.NavierStokes
