module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInk -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount

-- internal

/-!
# Choice of nominal printing frequency

An ordinary positive frequency. The `[inkMin, 2*inkMin]` window refers to
Euclidean length of the spatial momentum at arrival, in Eulerian coordinates.
Chosen small enough for gate placement using the standard printing room,
without depending on the layout. We aim regular slots assuming abstract
frequencies in `[.01,100]` and directional clearance .01 (sup norm) between
the printing label and each regular one.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

open Kit.Mount

private def Window [Epoch] (w : ℝ) : Prop :=
  ∃ C : ℝ, Ev (∀ late p, InkOK p → len p ∈ Set.Icc w (2*w) →
    let z := inkLaunch late p
    ∃ F, Ready (stationI (Ray.event gateTime z)) z.2 F ∧
      ‖F‖ ≤ C ∧ Aims F design.fan design.gateRadius 100)

-- end internal

/-- Lower end of printing frequency window. -/
def inkMin [Epoch] : ℝ := /-impl-/
  (Classical.epsilon (fun w : Set.Ioi (0 : ℝ) => Window w)).val

theorem inkMin_pos [Epoch] : 0 < inkMin := /-impl-/
  (Classical.epsilon (fun w : Set.Ioi (0 : ℝ) => Window w)).prop

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
