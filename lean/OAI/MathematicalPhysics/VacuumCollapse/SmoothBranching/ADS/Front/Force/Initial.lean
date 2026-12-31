module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Incoming force estimates

Following ADS, Y setup, incoming strip. This contract collects the regularity,
size and bandwidth of the force contributed by the artificial evolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open Action

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [RawKit] [Stage] [Strip.Seed]

/-- Incoming force along a trajectory. -/
structure Charged [Voyage] [Shot] [Span] : Prop where
  real : Ev (cbar incoming = incoming)
  mirror : Ev (reflectState .wall incoming = incoming)
  bw : Leak.Bw (N ^ (1.3 : ℝ)) (P 0 * N ^ (-0.8 * b)) incoming
  near : Near incoming 0
  temp_cost : OBall faint (temp 0.5) incoming m

class Lit : Prop where
  cont [Voyage] : Ev (WContinuousOn (temp 1) incomingAt controlSet)
  holds [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] : Charged

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
