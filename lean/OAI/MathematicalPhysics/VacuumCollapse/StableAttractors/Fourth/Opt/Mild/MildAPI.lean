module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.AmbientAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Finish -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.OfficeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.RoadAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI

-- internal

/-!
# Existence of optical charts on mild sectors

See `Opt.Mild` for the interface. Proof behind this API (tail fronts).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild

set_option autoImplicit false

public section
noncomputable section
open scoped Tactic.Generic

open Front Front.Milieu Front.Milieu.Finish -- internal

/-- Both versions of the optical charts are available. -/
theorem both (ps : List Rough.Probe) :
    Usually (∃ η w short long, Both ps η w short long) := /-impl-/ by
  generic ep =>
    obtain ⟨hc, W, hw⟩ := demand% writings
    have bk := (demand% Ep.uncutBook) Ep.tuned (.all Ep.tuned_norm)
    have : Ladder := demand% ladder
    exact MildArc.sectors (demand% Ep.rates_κ) bk hw (demand% openings) ps (demand% budget ps)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild
