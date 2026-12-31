module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubePlanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Dot

/-!
# Planner at the uncut host

Planning formulas in terms of the uncut fields (plainly `Pick`'s trial data
evaluated at the chosen slow draft). Properties at admissible knobs and
active lenses: `PlanBook`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon ER
variable [Epoch]

/-- Gauge lift from axis data at the start of the ribbon. -/
def uLift : ℋ (Knob → Kit.Lens → Four ℂ) := fun k l =>
  let t := (album l).s.lo + l.t
  let x := uDraftOn k
  Stitch.Dot.lift (x.rem (X.cons t Cyl.focus), x.slots t)

/-- Input to the planner; uses optics on `gHostNiceOn`. -/
def uBid : ℋ (Knob → Kit.Lens → Bid) := fun k l =>
  l.bid k.1 ((l.txLeg k.1).before (tensor (gHostNiceOn k))) (uLift k l)

/-- Resulting plan. -/
def uPlan : ℋ (Knob → Kit.Lens → Planner) := fun k l =>
  l.plan (uLoomOn k) (uBid k l)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
