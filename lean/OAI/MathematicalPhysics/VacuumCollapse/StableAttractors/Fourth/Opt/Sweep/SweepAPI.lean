module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.EventAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Finish -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.OfficeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.RoadAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI

-- internal

/-!
# Availability of sweep charts

See `Opt.Sweep` for the interface. Proof behind this API via
`Opt.EventAPI` (regular).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep

set_option autoImplicit false

public section
noncomputable section
open scoped Tactic.Generic

open Front Front.Milieu Front.Milieu.Finish -- internal

/-- Access to charts along sweep arcs in either regime of `Access`. -/
theorem access : Usually Access := /-impl-/ by
  generic ep =>
    obtain ⟨hc, W, hw⟩ := demand% writings
    obtain ⟨o, valid, sites⟩ := (demand% openings).narrow
    have bk := (demand% Ep.uncutBook) Ep.tuned (.all Ep.tuned_norm)
    have compact := demand% sweep_compact
    intro R i l T s e δ ps N hi hl le arc room safe dial
    refine ⟨?_, compact R i l T s e δ ps N hi hl le arc room safe dial⟩
    rintro rfl before
    obtain ⟨r, v, m, live⟩ := sites i l s e δ hi hl le arc room safe before
    exact ThinArc.single bk hw valid live m le
      (dial.resolve_right fun h => h.1 rfl) ps N

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep
