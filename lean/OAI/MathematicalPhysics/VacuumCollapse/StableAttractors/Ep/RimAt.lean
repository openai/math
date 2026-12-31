module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay

-- internal

/-!
# Leaving the work set

Trajectories crossing the radial barrier outwards have monotone work
membership. In particular for future causal nonzero tangents in
nearby metrics. Here we can use strict outward pointing (even on the
light cone) since the level is a bit outside.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt

set_option autoImplicit false

noncomputable section

open Filter Topology Set

variable [Epoch] [Cur] {a C : ℝ} (h : RimAt C) (ha : a ∈ levels)
include h ha
variable {y : X 4}

-- begin internal

lemma tube_near (hy : y ∈ Ep.work a) : ∀ᶠ z in 𝓝 y, z ∈ Cyl.tube 1 :=
  Cyl.continuous_rad.continuousAt.eventually
    (ge_mem_nhds (lt_of_le_of_lt ((h.work a ha).small hy) (by norm_num)))

lemma high (hy : radial y = a * rimDelta) : 0.1 * rimDelta ≤ radial y :=
  hy.ge.trans' (mul_le_mul_of_nonneg_right ha.1 h.delta.le)

-- end internal

public theorem work_interior_iff (hy : y ∈ Ep.work a) :
    y ∈ interior (Ep.work a) ↔ radial y < a * rimDelta := /-impl-/ by
  rw [mem_interior_iff_mem_nhds]
  refine ⟨fun hu => hy.2.lt_of_ne fun e => ?_, fun lt =>
    (h.tube_near ha hy).and
      ((h.reg y trivial).continuousAt.eventually (ge_mem_nhds lt))⟩
  have m : IsLocalMax radial y := (eventually_mem_set.mpr hu).mono fun _ hz => hz.2.trans e.ge
  have r := h.slope y hy.1 (h.high ha e)
  rw [m.fderiv_eq_zero, zero_apply, inv_nonpos] at r
  exact (zero_lt_one.trans_le h.one_le).not_ge r

/-- At a radial crossing, strictly positive speed; version without
normalization of the tangent. -/
public theorem work_speed (hy : y ∈ Ep.work a) (he : radial y = a * rimDelta)
    {g : Mat 4} {v : X 4} (tm : Temporal g) (d : dist g (station.G .inner y) ≤ rimDelta / C)
    (p : 0 < v 0) (f : Future g dtCov v) :
    0 < fderiv ℝ radial y v := /-impl-/ by
  have b := h.high ha he
  have r := h.speed y hy.1 b g d tm ((v 0)⁻¹ • v) (by simp [p.ne'])
    (f.smul (inv_nonneg.mpr p.le))
  rw [map_smul, smul_eq_mul] at r
  have q := (mul_pos (by norm_num) h.delta).trans_le b
  exact pos_of_mul_pos_right ((div_pos q (zero_lt_one.trans_le h.one_le)).trans_le r)
    (inv_nonneg.mpr p.le)

/-- If the radial function increases at the work boundary,
membership propagates backwards. -/
public theorem upstream {x : ℝ → X 4} {s t : ℝ} (le : s ≤ t) (win : x t ∈ Ep.work a)
    (path : ∀ u ∈ Icc s t, ContinuousAt x u ∧
      (x u ∈ Ep.work a → radial (x u) = a * rimDelta → 0 < deriv (radial ∘ x) u)) :
    x s ∈ Ep.work a := /-impl-/ by
  have c : ContinuousOn x (Icc s t) := fun u hu => (path u hu).1.continuousWithinAt
  have hc : IsClosed ((x ⁻¹' Ep.work a) ∩ Icc s t) := inter_comm .. ▸
    c.preimage_isClosed_of_isClosed isClosed_Icc (h.work a ha).closed
  refine hc.mem_of_ge_of_forall_exists_lt win le ?_
  rintro u ⟨hx, l, r⟩
  change x u ∈ Ep.work a at hx
  suffices h : ∀ᶠ v in 𝓝[<] u, x v ∈ Ep.work a from (h.and (Ico_mem_nhdsLT l)).exists
  obtain ⟨ct, p⟩ := path u ⟨l.le, r⟩
  rcases hx.2.lt_or_eq with lt | e
  · exact ct.continuousWithinAt
      (mem_interior_iff_mem_nhds.mp ((h.work_interior_iff ha hx).mpr lt))
  · have d := p hx e
    have j := OneWay.rising (differentiableAt_of_deriv_ne_zero d.ne').hasDerivAt d
    exact (ct.continuousWithinAt.eventually (h.tube_near ha hx)).and
      (j.1.mono fun _ lt => lt.le.trans hx.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt
