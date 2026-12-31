module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI

-- internal

/-!
# Good stations meet the basic zoom hypotheses
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

public section

noncomputable section

variable {c : Source.Config} [r : c.Ready] {S : Station c}

theorem winds (h : S.Good) : S.Winds := /-impl-/ by
  have le : 10*(c.N : ℕ∞) ≤ ↑(Aug.mid c) := by
    norm_cast
    have := r.many
    have := r.high
    unfold Aug.mid
    omega
  exact ⟨h.geo.toStationOpt, h.source, le_trans (by decide) r.large, h.frame_periodic,
    h.frame_valid, h.frame_ode, h.tracks,
    fun x hx => ((h.inner x hx).lower le).tensor,
    fun t ht => ((h.slots t ht).lower le).fst⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
