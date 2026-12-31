module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Provision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondCfg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Carve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Crown -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorRun -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Deliver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI

-- internal

/-!
# The exterior extension

The return as in [V] N, and its adaptation for Carve.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Ep

/-- Stock surgery: return a full stable station.
(`Enhanced` and the separate `Central` hypothesis retained for interface
stability; see `deliver` for a stronger result with explicit staging.) -/
theorem provide : BySchedule (
    ∀ {j : Job cfg} {v : Job.Venue j} {K : Scale} {a p : ℋ (Play cfg)},
    Provision j v K a p → j.order = 1 → j.root.Enhanced →
    ∀ {R : ℝ}, v.Central R →
    ∃ S : Station cfg, S.Good ∧ S.Stable ∧ S.v = j.root.v) := /-impl-/ by
  choose f h using deliver
  have u : BySchedule (5 * f preM < J) :=
    ((Early.num (show preM_stage < J_stage by decide)).map (fun m => 5 * f m)).lt_num_by_schedule
  refine (ready_by_schedule.and u).mono ?_
  intro _ g _ _ _ _ _ provision ord _ _ _
  obtain ⟨instanceReady, bound⟩ := g
  exact h preM rfl (show f preM ≤ root by unfold root; omega) provision ord

/-- Carve surgery: return a full stable station if given a suitable
exterior solution. -/
theorem play {c : Source.Config} [c.Ready]
    {j : Job c} {v : Job.Venue j} {K : Scale} {a p : ℋ (Play c)}
    (h : Provision j v K a p) (ord : 8 ≤ j.order) : Game j K p := /-impl-/ by
  obtain ⟨r, f, b⟩ := h.patch (by omega) zero_lt_one
  exact b.game ⟨b.atlas.sound, b.atlas.trained.base⟩ ord

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
