module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Puffer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard

/-!
# Relation of yard to laboratory

In particular, convention for the wall marking, **past** time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Wave

variable [Request] [Design] [Scene] [Puffer]

namespace Yard

/-- Spatial rotation at angular velocity `ω`. -/
def turn (ω : V 3) (t : ℝ) (n : S2) : S2 :=
  S2.rotate (S3.exp ((t / 2) • ω)) n

variable [UIdx]

/-- Laboratory metric in past time. -/
def past : Rep := Canvas.rev Puffer.g

/-- Laboratory wall marking. Past time at source and target. -/
def labMark (x : V 4) : cyl :=
  ((1 + Puffer.d0) * x 0, turn Puffer.ω (x 0) (sph.toSph (sp x)))

/-- Yard wall marking. Past time at source and target. -/
def mark [Yard] (x : V 4) : cyl := labMark (Yard.psi x)

end Yard

class YardGate [Yard] : Prop where
  tracks : Yard.TracksPast Yard.past

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
