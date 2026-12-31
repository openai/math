module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI

-- internal

/-!
# Meeting the axis

Orthogonality of null rays and transversality to the axis ray,
for [V] I and M. A ray coming from off-axis has *nonzero time
momentum* if it hits the axis at all (`pole`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Face

set_option autoImplicit false

noncomputable section

open Set Cyl Ray

variable {t u : ℝ} {z w : Phase 3}

/-- Null covector perpendicular to ray is proportional to its momentum. -/
public lemma normal_prop {G : GField} (hg : Ray.Good G 0 t z)
    {ξ : X 4} (hc : (G (Ray.event t z)).inv.bil ξ ξ = 0)
    (hz : ξ ⬝ᵥ Ray.event 1 (rhs G 0 t z) = 0) :
    ∃ r : ℝ, ξ = r • Ray.momentum G 0 t z := /-impl-/ by
  rw [hg.base, dotProduct_smul, smul_eq_zero, or_iff_right hg.tick_pos.ne'] at hz
  have ht := hg.metric.temporal
  apply ht.lorentz.inv.ortho_causal _ hc.le
  · intro e
    have v := hg.velocity_pos
    change 0 < (G _).inv.mv (Ray.momentum G 0 t z) 0 at v
    rw [e, Mat.mv_zero] at v
    exact lt_irrefl _ v
  · rw [ht.lorentz.inv.symm.bil, Mat.bil_eq_dot]
    exact hz
  · simpa [Ray.momentum] using (inv_bil_cov ht hg.rad.le).le

/-- Two null directions with vanishing pairing at a meeting point are one direction. -/
public lemma axis_prop {G : GField} (hg : Ray.Good G 0 t z) (hw : Ray.Good G 0 t w)
    (e : Ray.event t w = Ray.event t z)
    (hz : Ray.momentum G 0 t w ⬝ᵥ Ray.event 1 (rhs G 0 t z) = 0) :
    ∃ r > 0, w = Ray.dil r z := /-impl-/ by
  obtain ⟨r, hr⟩ := normal_prop hg (by
    rw [←e]; simpa [Ray.momentum] using inv_bil_cov hw.metric.temporal hw.rad.le) hz
  refine ⟨r, ?_, Prod.ext ?_ ?_⟩
  · have hp := hw.velocity_pos
    change 0 < (G (Ray.event t w)).inv.mv (Ray.momentum G 0 t w) 0 at hp
    rw [e, hr, Mat.mv_smul, Pi.smul_apply, smul_eq_mul] at hp
    exact pos_of_mul_pos_left hp hg.velocity_pos.le
  · simpa [Ray.event, Ray.dil] using congrArg X.tail e
  · simpa [Ray.dil, Ray.momentum, Ray.cov, X.tail_smul] using congrArg X.tail hr

variable {c : Source.Config} [c.Ready] {s : Station c}
variable (hs : s.Good)
include hs

-- begin internal

/-- The marked orbit in aligned coordinates. -/
lemma axial (t : ℝ) :
    ∃ z : Phase 3, ∀ u, Flows s.glass 0 t u z ∧ s.land t z u = X.cons u focus := by
  obtain ⟨_, hn⟩ := hs.hasNS
  have hc := hs.solves.charts
  let p := s.mark.orbit.p
  have ax (u) : s.orbit.phi (X.cons u focus) = Ray.event u (p u) := (hs.mark_ray u).symm
  have sol (u) := hn.north.sol.mono (subset_univ (uIcc t u))
  let z := s.align t (p t)
  have hz : s.euler t z = p t := hs.euler_align ..
  refine ⟨z, fun u => ?_⟩
  have seg : Segment s.glass t u z (tube 1) := by
    rw [← hs.euler_segment, hz]
    refine ⟨(sol u).flows, fun v _ => ?_⟩
    rw [(sol v).flow_eq, ←ax, hc.phi_tube (by norm_num)]
    exact interior_subset (hs.airGap_tube (hs.airGap_focus v).le)
  refine ⟨seg.flows, ?_⟩
  apply hc.homeo.injective
  change s.orbit.phi (s.land t z u) = s.orbit.phi (X.cons u focus)
  rw [hs.euler_land seg, hz, (sol u).flow_eq, ax]

-- end internal

/-- Arriving at the axis from off-axis is transverse: otherwise by
`axis_prop` and nullness of the axis, we were following the axis
all along. -/
public lemma pole (hg : Flows s.glass 0 t u z) (hx : z.1 ≠ focus)
    (hf : (flow s.glass 0 t u z).1 = focus) :
    Ray.momentum s.glass 0 u (flow s.glass 0 t u z) 0 ≠ 0 := /-impl-/ by
  obtain ⟨w, hw⟩ := axial hs u
  have e : Ray.event u (flow s.glass 0 t u z) = Ray.event u w := by
    have h := (hw u).2
    unfold land at h
    rw [flow_self] at h
    rw [h, Ray.event, hf]
  intro hz
  have d := (X.hasDerivAt_time u focus).congr_of_eventuallyEq (.of_forall fun a => (hw a).2)
  have hd := (hw u).1.event_deriv
  rw [flow_self] at hd
  obtain ⟨r, hr, eq⟩ := axis_prop (hw u).1.start hg.good e (by
    rw [hd.unique d, show axis (X 4) 0 = Pi.single 0 1 from rfl, dotProduct_single, hz, zero_mul])
  have e := hg.flow_symm
  rw [eq, (hw t).1.flow_dil hr] at e
  apply hx
  rw [←e]
  change X.tail (s.land u w t) = _
  rw [(hw t).2, X.tail_cons]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Face
