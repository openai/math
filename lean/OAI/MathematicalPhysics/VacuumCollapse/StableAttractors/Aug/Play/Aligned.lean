module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

-- internal

/-!
# The aligned metric of a solution

Temporal Lorentz signature with regularity. The slot chart preserving
time and invertibly charting space is what lets us pass to the pulled
metric `p.aligned`. In general we charge a derivative, but can have the
whole budget if the chart is smoother.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

public section

open scoped Source.Config

variable {c : Source.Config} {p : Play c} {k n : ℕ∞}

theorem Charts.phi_chart (h : p.Charts k) (hle : n+1 ≤ k) (x) :
    Ray.ChartAt n p.phi x := /-impl-/
  ⟨(h.phi_reg x).lower hle, .of_forall p.phi_time,
    (h.phi_det (le_add_self.trans hle) x).ne'⟩

theorem Solves.aligned_temporal_of_charts (h : p.Solves)
    (hk : k ≤ mid c) (hc : p.Charts (k+1)) {x} (hx : x ∈ p.D) :
    TemporalAt k p.aligned x := /-impl-/ by
  have hy : p.phi x ∈ p.lab Set.univ := ⟨x, ⟨hx, trivial⟩, rfl⟩
  exact (hc.phi_chart le_rfl x).temporalAt (.of_symm
    ((h.reg.g _ hy).lower hk).tensor (h.sol.ok.temporal _ hy)
    (.of_forall (ER.tensor_symm _)))

theorem Solves.aligned_temporal [c.Ready] (h : p.Solves) {x} (hx : x ∈ p.D) :
    TemporalAt ↑(mid c - 1) p.aligned x := /-impl-/
  h.aligned_temporal_of_charts (by budget c []) (h.charts.lower (by budget c [])) hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
