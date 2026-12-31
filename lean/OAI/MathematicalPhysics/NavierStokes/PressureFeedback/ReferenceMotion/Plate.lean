module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.Analysis.AsymptoticField.Vector


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ReferenceMotion

open Analysis.AsymptoticField

variable [Scale]

/-- Data of a T1 path. Physical slot units. -/
structure Playhead where
  /-- True Lagrangian motion with straight labels. -/
  y : 𝓡 × AsymptoticVector3 → AsymptoticVector3
  /-- Eulerian data including direction of variation. -/
  layer : HarmonicTransfer.Vortex
  ambient : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  /-- On the T1 winding disk: pulled-back impulse of the tension variation,
  in the compact gauge. -/
  m : 𝓡 × AsymptoticVector3 → AsymptoticVector3

namespace Playhead
variable (p : Playhead)

/-- Label deformation gradient. -/
def F (z : 𝓡 × AsymptoticVector3) := jacobianWithin Set.univ (fun x => p.y (z.1, x)) z.2

/-- Variation velocity at labels. -/
def credit (z : 𝓡 × AsymptoticVector3) := p.layer.b1 z.1 (p.y z)

end Playhead

structure Setlist where
  play : ℕ → Playhead
  /-- Common planar impulse of the zero-stress motion. -/
  n : AsymptoticVector3 → AsymptoticVector3
  /-- Fixed inner compact. -/
  k : Set AsymptoticVector3

class Plate where
  list : Setlist

namespace Plate

variable [Plate]

abbrev play := Plate.list.play
abbrev n := Plate.list.n
abbrev k := Plate.list.k

/-- The motion of path i. -/
abbrev y (i) := (play i).y

end Plate

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
