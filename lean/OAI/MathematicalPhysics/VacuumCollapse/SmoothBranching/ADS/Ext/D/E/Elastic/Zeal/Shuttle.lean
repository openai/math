module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage

/-!
# Returns and allowances at a choke

The compact-transmission problem (F.D8–9): stress payments and slack.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} (o : Office b) (j : ℕ)

/-- Incumbent whose fragile activity can be removed, for estimation. -/
structure Satiety (u : Packet b.page) : Prop extends Incumbent o j u where
  erase : ∃ v, Incumbent o j v ∧ keep (.veteran j) v = v ∧ Price (b.pay j 0.201) (u - v)

/-- Payment from a compact metric increment c. We take the differential
at the **actual incumbent**, not at zero. -/
def fx (u c : Packet b.page) : Packet b.page :=
  due o (.host j) (force o.rig u c)

/-- An allowed loss. On the mean the slack is recoverable in terms of its
divergence; on pure oscillatory modes we allow a remainder if invisible
in tests. -/
structure Slack (f : Packet b.page) : Prop where
  bill : Bill o j f
  core : keep .core f = f
  mean (p : ℝ) : Price p (divNom o.rig (center f)) →
    Price (p - b.f * b.page.v 222.25) (center f)
  pure : o.Free f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
