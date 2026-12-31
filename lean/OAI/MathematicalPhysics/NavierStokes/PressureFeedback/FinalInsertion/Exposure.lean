module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Ship
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField MovingDomain Set Cadence
open BufferedCylinder (Day Hall)
open VR (bill)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Station shift in **offsets** (and tapered). -/
class Filtered where
  hue : Pt → AsymptoticVector3

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [WindingPlacement.Interlude]
variable [Material.Farm] [LaunchLabels.Address]
variable [Tracery] [Stage] [Nominal]

open Nominal Tracery

/-- Extra warm segments of the nominal. After F: passive costs with
a local depth tag and full signal format. Also price throughout,
including the segments before F. -/
class Bright : Prop where
  look {i} : nodeF ≤ i → i < nodeV →
    VR.LookBlue screen (LaunchDepth.Track.pairBand t2 i) arena (d₂ true i)
      (picture.footage i) WindingPlacement.active (R₂ i)
  price {i} : i ≤ nodeV → ∀ β, ∀ q ∈ stint i ×ˢ arena,
    let Y := picture.leg i β
    let d := d₂ true i q.1
    ‖Geo.bar d (MovingDomain.frame Y q)‖ ≤ bill 810 ∧
    ‖MovingDomain.strainY Y q‖ ≤ bill 305 ∧
    ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ ≤ bill 810 / d

variable [Handoff]

section
variable [Filtered]

abbrev cart := picture.carriage Filtered.hue

/-- Continuation by the station. The shift field is tapered to zero
near the transition, still leaving a good view. Also a strain bound
throughout and tiny vorticity still early. -/
class Clear : Prop where
  look : VR.LookBlue screen span arena (d₂ true nodeV) cart.station WindingPlacement.active (R₂ nodeV)
  fades (b) : ‖b - t2.gate nodeV‖ < Cadence.collar →
    ∀ p ∈ arena, ∀ β, cart.station.u (b, p, β) = 0
  speed : ∀ β, ∀ q ∈ span ×ˢ arena,
    ‖MovingDomain.strainY (picture.station β) q‖ ≤ Real.exp (1.099 * p.B 700)
  deep : ∀ β, ∀ q ∈ span ×ˢ arena,
    q.1 ≤ Leader.turn + 3 * cpowN (-p.S 208) →
    ‖MovingDomain.curlY (picture.station β)
      (MovingDomain.dot (picture.station β)) q‖ ≤ Guard.micro 310

end

/-- Identify the sites with these station labels at zero offset. -/
class Candid [Cage.Sites] : Prop where
  same : Cage.Sites.Y = picture.station 0

end PressureFeedback.FinalInsertion.Gallery

/-!
## Site shear on slits

Approximate constancy of the scaled velocity gradient,
by a shear (one per slit and site). This issues the geometry for
the late-mode strip argument of RY.
-/

namespace PressureFeedback.FinalInsertion
open Analysis.AsymptoticField

variable [Scale] [Params] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Material.Farm]
variable [Cage.Sites]

class Quiescent : Prop where
  lurch (I C) : Leader.Slit I C → Cage.Sites.Lurch I C

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
