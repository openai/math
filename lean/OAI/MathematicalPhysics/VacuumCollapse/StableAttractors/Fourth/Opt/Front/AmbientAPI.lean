module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Ambient
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb.AmbientRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI

-- internal

/-!
# Ambient estimates for optical charting

The exterior and interior host in straight optical charts meet all the
requirements (see `Opt.Ambient`) for the ribbon constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false

noncomputable section
open scoped Price Tactic.Generic

-- begin internal

private theorem world : Usually Amb.World := by
  generic e =>
    have := demand% ladder
    have tape := (demand% Ep.tapeBook) Ep.tuned (.all Ep.tuned_norm)
    refine ⟨demand% Ep.Fill.climate, demand% Ep.Fill.match_aux,
      (demand% Ep.uncutBook) Ep.tuned (.all Ep.tuned_norm),
      tape.part, tape.inner ?_, demand% Ep.rates_good, demand% Ep.rims⟩
    have r : Ep.σI ≤ Ep.σSolver := by price only
    exact .all ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le Ep.H.one_lt.le r⟩

-- end internal

public theorem ambient :
    Usually (∀ (R : Region) (j : Task) (b : Bill),
      Paid R j b.book → Ambient R j b.book) := /-impl-/
  world.mono fun _ _ _ _ => Amb.ambient

public theorem budget (ps : List Rough.Probe) :
    Usually (∀ b : Bill, Paid .interior .wide b.book → Budget ps b.book) := /-impl-/ by
  apply Usually.mono (world.and (Amb.Wide.budgeted ps))
  rintro _ ⟨_, bound⟩ b -
  exact Amb.Wide.budget ps bound b.book

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
