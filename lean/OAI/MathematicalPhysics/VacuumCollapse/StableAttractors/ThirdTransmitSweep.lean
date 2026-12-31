module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPath

/-!
# More path definitions

`swept` for geometric analysis of the fan in terms of directions,
`Live` to discuss the bend itself without requiring strict times.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Transmit

/-- Normalize a spatial momentum. -/
def momDir (p : X 3) : X 3 := (len p)⁻¹ • p

def paired (g : Mat 4) (n : X 4) (p : X 3) : X 4 :=
  (g.bil (Ray.vel g 0 p) n)⁻¹ • Ray.vel g 0 p

/-- Unit momentum in the swept fan, in terms of endpoint and pole directions
alone. All directions forward-oriented.

Idea: normalize velocities by unit pairing with the pole, interpolate
linearly there modulo the pole, then correct in the pole direction to
stay null. Compare the interpolation of `turn` in `Leg.frame`. -/
def swept (g : Mat 4) (i o r : X 3) (θ : ℝ) : X 3 :=
  let n := -Ray.vel g 0 r
  let a := paired g n i
  let b := paired g n o
  let v := (1 - θ) • a + θ • b - (θ * (1 - θ) * g.bil a b) • n
  momDir (X.tail (g.mv v))

end Transmit

namespace Leg

/-- A compatible bend with regular incoming flight, allowing zero times. -/
structure Live (l : Leg) (G : X 4 → Mat 4) : Prop extends Fits l G where
  incoming : Ray.Flows G 0 l.start l.t l.z

end Leg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
