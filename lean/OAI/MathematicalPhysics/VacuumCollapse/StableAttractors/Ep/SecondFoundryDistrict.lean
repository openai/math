module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled

-- internal

/-!
# Flight tube design accompanying the installed station (Kit.2)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/-- Tube design, including district. -/
def design [Epoch] : Passage.Design := /-impl-/
  Foundry.anchor.d

abbrev district [Epoch] := design.district

/-- Interior metric (extended) for planning the placement. -/
abbrev stationI [Epoch] : ℋ Cyl.GField := station.wide .inner

abbrev flatI [Epoch] := flatStation.wide .inner

theorem early_design : Early 40000001 design := /-impl-/
  Foundry.early_anchor.map (fun a => a.2.d)

theorem site_eq [Epoch] : site = design.site := /-impl-/
  Eq.refl _

theorem gateTime_eq [Epoch] : gateTime = design.time := by
  unfold gateTime
  rw [site_eq]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
