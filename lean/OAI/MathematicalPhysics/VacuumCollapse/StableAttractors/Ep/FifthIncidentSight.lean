module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv

-- internal

/-!
# Printing beam sight

Centered aligned chart, label coordinates of incoming beam plus the
longitudinal coordinate. See Send.8, Canon.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

/-- Local inverse of the chart. -/
def sightBack [Epoch] : ℋ (Fibre → X 3 × ℝ → X 4) := /-impl-/
  fun f => localInv (fun x => (printY f x, x 1)) 0

/-- Label-longitudinal chart of the printing beam, with eikonal. -/
@[expose] def sight [Epoch] : ℋ (Fibre → Sight) :=
  fun f => { phi := fun x => printY f x 2
             Y := printY f
             back := sightBack f }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
