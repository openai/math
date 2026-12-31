module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Parameters and staging for the polar fan

See `Relay.Margin`, `Relay.Grain`. Use small positive grain, then small
positive scale; customize the thresholds to pay also for estimates
in `Pole.Lode`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section

variable [Request] [Design] [Forecast] [Block] [Lode]

/-- Conditions for deploying the polar fan. -/
class Invited [Grain] [Margin] : Prop where
  tiny : Grain.p ≤ 1 / 10^500
  small : Margin.ceiling ≤ Grain.p ^ 500
  firing [Zoom] {m : K} (hm : m ≤ K.real Margin.ceiling) :
    ∀ E β, Lode.Firing Lode.box (K.real Grain.p) m E β

/-- After choosing grain, it suffices to meet a ceiling. -/
class Eligible [Grain] : Prop where
  prepares : Prepares fun _ => Invited

theorem invite : PreGrains fun _ => Eligible := by
  obtain ⟨b,hb,h⟩ := Lode.small
  refine ⟨min b (1 / 10^500), lt_min hb (by positivity), fun g hg => ?_⟩
  obtain ⟨h1,h2⟩ := le_min_iff.mp hg
  obtain ⟨d,hd,H⟩ := h _ g.pos h1
  refine ⟨min d (g.p ^ 500), lt_min hd (pow_pos g.pos _), fun m hm => ?_⟩
  obtain ⟨ha,hb⟩ := le_min_iff.mp hm

  exact ⟨h2, hb, fun hm => H (hm.trans (K.real_strictMono.monotone ha))⟩

end

/-! ## Contribution of the polar pen -/

variable [Request] [Design] [Forecast]

class Show where
  piece : Piecework

class Fit [Show] [PiecerAll] : Prop where
  eq : Piecer.piece .pole = Show.piece

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
