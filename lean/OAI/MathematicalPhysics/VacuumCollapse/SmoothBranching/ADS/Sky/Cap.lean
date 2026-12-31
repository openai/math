module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastSkyBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena

/-!
# Passing the cap disk to the greatest development

In the reference construction we keep track of its anchor.
It becomes a full Cauchy disk in the solution, disjoint
from the launch disk; this will allow us to argue via the exterior
chart, not needing to identify more than the data on an annulus
of the cap disk.

`ZoneAPI` uses these disks to give the trapped
sphere and completeness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section

open Ultra Align
open scoped ContDiff

/-- In the reference, launch and embedded anchor. Its rim time
is `T + r0 - m * (2 - δ)` in the final marking. -/
def Capped [Request] [Design] [Moment] (δ : ℝ) (g : Rep) (R : Scale) : Prop :=
  let X := R.ref
  ∃ σ τ, R.Decked Request.k σ ∧
    X.W.Whole X.U σ ∧ X.W.rim σ = Prod.mk R.T ∧
    X.W.Whole X.U τ ∧ Disjoint (σ '' disk) (τ '' disk) ∧
    Anchors δ g (X.W.reverse.remark (cylShift (R.T + r0))) τ

class ZoneAPI [Request] [Design] [Scene] [Arenas] : Prop where
  formation : Ev (∀ R : Scale, R.Good Request.k →
    Capped Arenas.δ arena.cap R → Formed R.ref ∧ R.Beacon Request.k)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
