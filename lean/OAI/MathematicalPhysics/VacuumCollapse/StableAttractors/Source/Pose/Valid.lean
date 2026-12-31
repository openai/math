module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Scale at a source event

When using settings normalized on the unit tube, pose events see
the prescribed scale covector −dt. For its use in the amplitude
equation see also `Conductor.plays_unit`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid

set_option autoImplicit false

public section

open ER Cyl Filter Topology

variable {c : Config} {z : Pose c} (hz : z.Valid)

include hz

theorem event_inside (t : ℝ) : z.event t ∈ interior (tube 1) := /-impl-/ by
  rw [tube_interior]
  exact (hz.rad_event_lt t).trans (by norm_num)

theorem scale_cov {p : Settings} (he : ∀ x ∈ tube 1, p.ell x = -(x 0)) (t : ℝ) :
    Raw.z (p.base.a (z.event t)) = -dtCov := /-impl-/ by
  have e : p.ell =ᶠ[𝓝 (z.event t)] fun x => -(x 0) :=
    Eventually.mono (mem_interior_iff_mem_nhds.mp (hz.event_inside t)) he
  funext i
  change pd i p.ell _ = _
  rw [pd_congr i e, pd_neg, pd_apply i (f := fun y => y) differentiableAt_id, pd_id]
  simp [dtCov, Pi.single_apply, eq_comm]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Pose.Valid
