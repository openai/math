module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.API

/-!
# Two basic smallness requirements on the persistent scale
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Grain]

class ExtraSmall [Margin] : Prop where
  tiny : Margin.ceiling ≤ Grain.p ^ 30 / 1000
  stability : ∃ C : ℝ, Geod.Stability 100 C ∧ C * Margin.ceiling ≤ 1

theorem ExtraSmall.prepares [Geod.StabilityAPI] :
    Prepares (fun _ => ExtraSmall) := by
  obtain ⟨C,h⟩ := Geod.StabilityAPI.stability 100
  have p := Grain.pos
  have p' := lt_of_lt_of_le zero_lt_one h.one_le
  exact ⟨min (Grain.p ^ 30 / 1000) (1 / C), by positivity, fun _ e =>
    ⟨(le_min_iff.mp e).1, C, h, (le_div_iff₀' p').mp (le_min_iff.mp e).2⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
