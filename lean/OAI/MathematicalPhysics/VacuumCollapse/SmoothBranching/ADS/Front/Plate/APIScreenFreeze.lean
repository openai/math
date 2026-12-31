module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data

/-!
# Emission followed by free transport

Following ADS Y. The hard energy model consists of charges
born on the artificial strip. Past emission the charge on
each ray is frozen, except for a taper and frequency factor.
We use the **marked** ray's frequency for this factor but
keep the offset for phase-space labeling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open Action Null

variable [Request] [Design]

/-- A taper condition. -/
structure Taper [Moment] [Tempo] (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 w
  bounds (t : ℝ) : |w t| + |deriv w t| ≤ 10
  one (t : ℝ) (h : sigma * t ≤ 0.8 * chi * Real.log N) : w t = 1
  zero (t : ℝ) (h : sigma * t ≥ 3 * chi * Real.log N) : w t = 0

variable [Scene] [Pace] [WGeo.Yard]

structure Label [UIdx] (w : ℝ → ℝ) (f : Flash) (a : Bool) (n : S2) (c : ℝ) : Prop where
  path (t : ℝ) :
    f.path t = ((Optic.off a n t).1, sph.toSph (Optic.off a n t).2)
  before (t : ℝ) (h : t < Strip.time (-15)) : f.energy t = 0
  after (t : ℝ) (h : Strip.time 1 ≤ t) :
    f.energy t = w t * rad (Optic.mark a n t).2 * c

def Frozen (era : Hy Era) : Prop :=
  Ev (∃ w : ℝ → ℝ, Taper w ∧ ∀ f ∈ era, ∃ a n c, Label w f a n c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
