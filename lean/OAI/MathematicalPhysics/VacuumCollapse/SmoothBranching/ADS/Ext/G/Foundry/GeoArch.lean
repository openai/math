module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry

/-!
# Day geometry forecast

Interface for stage preparation:

* `likely`: absolute controls for the seed geometry
* `repair`: working fleet for a day
* `small`: option of assuming the slack as small as desired
* `air`: absolute controls for slab work on the real seed

The fact all these only require assumptions enforceable by
envelopes is important: in spirit they are low-order controls,
even if e.g. device of repairing a pencil to **exact** one at
price scale itself takes advantage of high regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Ultra

class ArchSea [Request] [Design] [Block] [Foundry] : Prop where
  likely : Established model (fun s => s.Likely)
  repair : Established model (fun s => s.Repair)
  small (ε : ℝ) : 0 < ε → Established model (fun s => s.seed.slack ≤ K.real ε)
  air : ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η →
    Envelope model {s | s.air C η ∧ s.m ≤ η ∧ s.gap ≤ η}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry
