module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.RInfinityFarDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord

-- internal

/-!
# Far metric: physical-side geometry (V.R2.2)

Outputs needed in the global causal argument. Proofs and conformal-side
analysis: `Arrival`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {F : Far} {d : ℝ} (h : F.OK d)
include h

theorem metric {x : X 4} (hx : x ∈ F.domain d) (hx0 : x 0 < 0) :
    MetricAt 100 F.g x := /-impl-/
  h.metric_g hx hx0

theorem temporal {x : X 4} (hx : x ∈ F.domain d) (hx0 : x 0 < 0) :
    Temporal (F.g x) := /-impl-/
  h.temporal_g hx hx0

theorem optical_g {x : X 4} (hx : x ∈ F.domain d) (hx0 : x 0 < 0) :
    Opt.Form x (F.g x) := /-impl-/
  h.optics_g hx hx0

theorem vac_g {x : X 4} (hx : x ∈ F.domain d) (hx0 : x 0 < 0) :
    ric F.g x = 0 := /-impl-/ by
  rw [← h.vac x hx hx0]
  change ric (F.scale ^ 2 • Opt.phys F.h) x = _
  rw [ric_smul (pow_ne_zero _ h.scale_pos.ne')]

theorem future_iff {x : X 4} (hx : x ∈ F.domain d) (hx0 : x 0 < 0) (v : X 4) :
    Future (F.g x) dtCov v ↔ Future (F.h x) (Opt.τ x) v := /-impl-/
  h.future_g hx hx0 v

/-- Physical future causal geodesic arriving at Scri is null and affinely complete. -/
theorem arrive {I : Set ℝ} (hn : I.Nonempty) (ho : I.OrdConnected)
    {x v : ℝ → X 4} (g : Coord.Geodesic F.g x v I)
    (xm : MapsTo x I {z ∈ F.domain d | z 0 < 0})
    (fut : ∀ t ∈ I, Future (F.g (x t)) dtCov (v t))
    {p : X 4} (hp : p 0 = 0) (arr : Tendsto x (Filter.map ((↑) : I → ℝ) atTop) (𝓝 p)) :
    (¬ BddAbove I) ∧ ∀ t ∈ I, Lightlike (F.g (x t)) dtCov (v t) := /-impl-/ by
  let r : F.Arrival d := ⟨h, I, hn, ho, x, v, g, xm, fut, p, hp, arr⟩
  exact ⟨r.complete, r.lightlike⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Far.OK
