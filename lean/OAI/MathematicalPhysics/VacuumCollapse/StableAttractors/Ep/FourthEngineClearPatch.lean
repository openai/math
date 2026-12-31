module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

-- internal

/-!
# Clearance on sensor patch

The sensors are placed in clear interior points in the sense of the
oscillatory tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section
open scoped Tactic.Generic

theorem Wedges.axis_clear_iff [Epoch] (h : Wedges) (x : ℋ (X 4)) :
    AxisClear x ↔ OffAxis x := /-impl-/
  (h.off_iff x (levEv 55)).symm

theorem clear_readPatch :
    Usually (∀ x : ℋ (X 4), Ev (x ∈ readPatch) → ClearIn x) := /-impl-/ by
  generic e =>
    obtain ⟨r, hr, h⟩ := demand% wedge_readPatch
    obtain ⟨C, pos, hc⟩ := (demand% Kit.spacing).atlas_pos
    have hm : 0 < min r C⁻¹ := lt_min hr (inv_pos.mpr pos)
    intro x hx
    refine ⟨?_, r, .all hr, (K.const_mag hr.ne').lo,
      (h.and hx).mono fun hh => hh.1 _ (levN 20) _ hh.2⟩
    refine ⟨_, .all hm, (K.const_mag hm.ne').lo, ?_⟩
    evt [h, hc, hx]
    rintro y (hay | ⟨s, hs, t, ht, rfl⟩)
    · exact (min_le_left ..).trans (le_of_not_gt fun hlt =>
        hay.2 (h _ (levN 55) _ hx (Metric.mem_closedBall'.mpr hlt.le)))
    · obtain ⟨p, hp, rfl⟩ := Region.mem_rulings.mp hs
      have here : (Kit.Cast.rule p).Has t :=
        ⟨ht, fun h => (h ⟨_, rfl⟩).elim, by rintro ⟨_, _, he⟩; cases he⟩
      rw [dist_comm]
      exact (min_le_right ..).trans ((hc.flight (c := .rule p) hp).fir here _ hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
