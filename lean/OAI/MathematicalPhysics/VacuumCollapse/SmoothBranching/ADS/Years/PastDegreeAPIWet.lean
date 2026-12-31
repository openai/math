module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ReflectPastDegreeAPIContinuous
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Continuity contracts

For degree theory (ADS ydegree), the scores need to be continuous
on the reversal domain `wet`. We use continuity of the fields there,
in appropriate weighted spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open Micro RM Ultra

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel]

/-- Continuity of the normalized field v.
Also asks a size/conormal regularity property at the starting controls. -/
class CargoWet [Cargo] : Prop where
  v [Voyage] (s : ℝ) : Ev (WContinuousOn (temp s) rawVAt wet)
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [AtStart] [Afloat] (k : ℕ) :
    MotifOver k faint m rawV

/-- Continuity of the untied field and pair. -/
class TowWet [Tow] : Prop where
  u [Voyage] (s : ℝ) : Ev (WContinuousOn (temp s) rawUAt wet)
  x [Voyage] (s : ℝ) : Ev (WContinuousOn (temp s) pairXAt wet)
  wave [Voyage] (s : ℝ) : Ev (WContinuousOn (full s) (fun w => wavePart (pairXAt w)) wet)

/-- Continuity of the front. -/
class AuroraWet [Aurora] : Prop where
  front [Voyage] : Ev (WContinuousOn (full 1) frontAAt wet)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
