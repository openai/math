module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasNear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalHLGeom -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Geometry of the early slab

API:
* `UseAt` for the auxiliary regularity in unified coordinates:
  metric, orientation, clocks, switching coordinates.
* Under just `Regular`, also the horizon, metric up through
  that horizon (even in `throughSet`), and resulting panels and slabs.
* Under `Sound`, vacuum and full-order regularity.

In particular `gap_null`: on the horizon the gap is regular
with future null gradient. This yields an `EdgeAt` in the spacetime
through the horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab

set_option autoImplicit false
public section
noncomputable section

open Cyl Set Filter Topology
open scoped Accelerate FastAdditive

variable {E : EarlySlab} {k : ℕ∞} {x : X 3} {y : X 4}

/-! ## Unified coordinates -/

theorem continuous_t : Continuous t := /-impl-/
  continuous_rad.sub (continuous_apply _)

theorem t_cons (a : ℝ) (x : X 3) : t (X.cons a x) = len x - a := /-impl-/ by
  rw [t, rad_cons, X.cons_zero]

theorem t_reg (hy : 0 < rad y) : CAt ⊤ t y := /-impl-/
  (rad_cAt hy).sub (contDiff_apply ℝ ℝ 0).contDiffAt

theorem zone_iff (hy : y ∈ zone) :
    ∀ᶠ z in 𝓝 y, z ∈ zone ↔ 0 ≤ z 0 := /-impl-/ by
  filter_upwards [continuous_t.continuousAt.eventually (gt_mem_nhds hy.2.1),
    continuous_rad.continuousAt.eventually (gt_mem_nhds hy.2.2)]
    with z ht hr using ⟨fun h => h.1, fun h => ⟨h, ht, hr⟩⟩

theorem thick_zone : Thick zone := /-impl-/ by
  have h2 : Thick ((fun x : X 4 => x 0) ⁻¹' Ici 0) := by
    have c : Continuous (fun x : X 4 => x 0) := continuous_apply _
    have o : IsOpenMap (fun x : X 4 => x 0) := isOpenMap_eval _
    rw [Thick, ← o.preimage_interior_eq_interior_preimage c,
      ← o.preimage_closure_eq_closure_preimage c, interior_Ici, closure_Ioi]
  refine h2.relOpen ⟨fun _ h => h.1, fun x hx => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (zone_iff hx).filter_mono nhdsWithin_le_nhds]
    with z hz e using e.mpr hz

theorem isOpen_disc : IsOpen disc := /-impl-/
  isOpen_lt continuous_len continuous_const

theorem zone_initial : X.cons 0 x ∈ zone ↔ len x < 0.49 := /-impl-/ by
  constructor
  · intro h
    have := h.2.1
    rwa [t_cons, sub_zero] at this
  · intro h
    exact ⟨by rw [X.cons_zero], by rwa [t_cons, sub_zero],
      by rw [rad_cons]; exact h.trans (by norm_num)⟩

theorem orient_inner (hy : rad y ≤ 0.75) : orient y = dtCov := /-impl-/
  ite_eq_left hy

theorem mem_core {a : ℝ} :
    X.cons a x ∈ core ↔ 0 ≤ a ∧ len x ≤ 0.45 := /-impl-/ by
  change (0 ≤ X.cons a x 0 ∧ rad (X.cons a x) ≤ 0.45) ↔ _
  rw [X.cons_zero, rad_cons]

theorem time_cross (y : X 4) : cross .inner y 0 = t y := /-impl-/ cross_time _ _

theorem zone_outer (hy : y ∈ zone) (ge : 0.5 ≤ rad y) :
    cross .inner y ∈ slab (early .outer) := /-impl-/ by
  have pos : 0 < rad y := lt_of_lt_of_le (by norm_num) ge
  exact ⟨by
    rw [tube_mem, rad_cross ⟨pos, hy.2.2⟩]
    exact (sub_le_sub_left ge _).trans (by norm_num),
    by rw [time_cross]; exact hy.2.1.le⟩

/-! ## Overlap -/

namespace UseAt

variable (h : E.UseAt k y)
include h

theorem rad_lt : rad y < 1.5 := /-impl-/
  h.2.2.2

theorem radial (ge : 0.5 ≤ rad y) : rad y ∈ Ioo 0 1.5 := /-impl-/
  ⟨lt_of_lt_of_le (by norm_num) ge, h.rad_lt⟩

theorem good_inner (le : rad y ≤ 1) : GoodAt k (E.pair .inner) y := /-impl-/
  h.1.good _ _ ⟨le, h.2.1⟩

theorem good_outer (ge : 0.5 ≤ rad y) :
    GoodAt k (E.pair .outer) (cross .inner y) := /-impl-/
  h.1.good _ _ (zone_outer h.2 ge)

theorem agree (hy : y ∈ over) :
    E.pair .inner y = pullMetric (cross .inner) (E.pair .outer) y := /-impl-/
  h.1.agree_inner hy (by rw [time_cross]; exact h.2.2.1.le)

theorem inner (le : rad y ≤ 1) : E.g y = E.pair .inner y := /-impl-/ by
  unfold g
  split_ifs with hn
  · rfl
  · exact (h.agree ⟨le_trans (by norm_num) (not_le.mp hn).le, le⟩).symm

theorem outer (ge : 0.5 ≤ rad y) :
    E.g y = pullMetric (cross .inner) (E.pair .outer) y := /-impl-/ by
  unfold g
  split_ifs with le
  · exact h.agree ⟨ge, le.trans (by norm_num)⟩
  · rfl

theorem eventually (ge : 0.5 ≤ rad y) : ∀ᶠ z in 𝓝 y, E.UseAt k z := /-impl-/ by
  have pos : 0 < y 0 := (sub_lt_self_iff (rad y)).mp (h.2.2.1.trans_le (le_trans (by norm_num) ge))
  filter_upwards [zone_iff h.2, (continuous_apply _).continuousAt.eventually (lt_mem_nhds pos)]
    with z e hz using ⟨h.1, e.mpr hz.le⟩

theorem eq_inner (lt : rad y < 1) : E.g =ᶠ[𝓝 y] E.pair .inner := /-impl-/ by
  rcases lt_or_ge (rad y) 0.5 with lt' | ge
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds lt')] with z hz
    exact ite_eq_left (hz.le.trans (by norm_num))
  · filter_upwards [h.eventually ge, continuous_rad.continuousAt.eventually (gt_mem_nhds lt)]
      with z hz hr using hz.inner hr.le

theorem eq_outer (gt : 0.5 < rad y) :
    E.g =ᶠ[𝓝 y] pullMetric (cross .inner) (E.pair .outer) := /-impl-/ by
  filter_upwards [h.eventually gt.le, continuous_rad.continuousAt.eventually (lt_mem_nhds gt)]
    with z hz hr using hz.outer hr.le

/-- Local metric: the charts agree, so use either at the switch. -/
theorem metric : MetricAt k E.g y := /-impl-/ by
  rcases lt_or_ge (rad y) 1 with lt | ge
  · exact (h.good_inner lt.le).metricAt.congr (h.eq_inner lt)
  · have gt : 0.5 < rad y := lt_of_lt_of_le (by norm_num) ge
    have hr := h.radial gt.le
    exact ((h.good_outer gt.le).metricAt.pull (cross_cAt hr.1) (cross_det hr)).congr
      (h.eq_outer gt)

end UseAt

/-! ## Orientation and clocks -/

theorem tp_dtCov {d : ℕ} (A : Mat 4 d) : A.tp.mv dtCov = A 0 := /-impl-/
  funext fun j => Mat.mv_axis_apply _ 0 j

theorem pd_t (hy : 0 < rad y) : (fun i => pd i t y) = jac (cross .inner) y 0 := /-impl-/ by
  rw [← funext time_cross]
  funext i
  exact (pd_apply i (cross_cAt hy).diff1 0).trans (jac_apply _ _ _ _).symm

namespace UseAt

variable (h : E.UseAt k y)
include h

theorem temp (le : rad y ≤ 1) : Oriented (E.g y) dtCov := /-impl-/
  (h.inner le).symm ▸ (h.good_inner le).temporal

theorem switch (hr : rad y ∈ Icc 0.45 1) : SwitchTime (E.pair .inner) .inner y := /-impl-/
  h.1.both _ ⟨hr.2, h.2.1⟩ hr.1

theorem oriented : Oriented (E.g y) (orient y) := /-impl-/ by
  unfold orient
  split_ifs with le
  · exact h.temp (le.trans (by norm_num))
  · have ge : 0.5 ≤ rad y := le_trans (by norm_num) (not_le.mp le).le
    rw [h.outer ge, ← tp_dtCov (jac (cross .inner) y)]
    exact Oriented.pull (h.good_outer ge).temporal (cross_det (h.radial ge))

theorem time_inner (le : rad y ≤ 1) : IsTime (E.g y) (orient y) dtCov := /-impl-/ by
  refine (h.temp le).isTime_symm ?_
  unfold orient
  split_ifs with hn
  · exact (h.temp le).isTime
  · rw [h.inner le]
    exact h.switch ⟨le_trans (by norm_num) (not_le.mp hn).le, le⟩

theorem time_row (ge : 0.45 ≤ rad y) :
    IsTime (E.g y) (orient y) (jac (cross .inner) y 0) := /-impl-/ by
  by_cases le : rad y ≤ 0.75
  · have lt : rad y ≤ 1 := le.trans (by norm_num)
    rw [orient_inner le, h.inner lt]
    exact h.switch ⟨ge, lt⟩
  · rw [show jac (cross .inner) y 0 = orient y from (ite_eq_right le).symm]
    exact h.oriented.isTime

theorem time_t (ge : 0.45 ≤ rad y) :
    IsTime (E.g y) (orient y) (fun i => pd i t y) := /-impl-/ by
  rw [pd_t (lt_of_lt_of_le (by norm_num) ge)]
  exact h.time_row ge

theorem time_rad (hr : rad y ∈ Icc 0.45 1) :
    IsTime (E.g y) (orient y) (fun i => pd i rad y) := /-impl-/ by
  rw [h.oriented.time_iff (h.time_inner hr.2), h.inner hr.2]
  exact (h.switch hr).time_r (lt_of_lt_of_le (by norm_num) hr.1) (h.good_inner hr.2).temporal

-- begin internal

private theorem time_pull (ge : 0.5 ≤ rad y) :
    IsTime (E.g y) (orient y) ((jac (cross .inner) y).tp.mv dtCov) := by
  rw [tp_dtCov]
  exact h.time_row (le_trans (by norm_num) ge)

-- end internal

theorem future_inner (le : rad y ≤ 1) (v : X 4) :
    Future (E.g y) (orient y) v ↔ Future (E.pair .inner y) dtCov v := /-impl-/ by
  rw [h.oriented.future_iff (h.time_inner le), h.inner le]

theorem timelike_inner (le : rad y ≤ 1) (v : X 4) :
    Timelike (E.g y) (orient y) v ↔ Timelike (E.pair .inner y) dtCov v := /-impl-/ by
  rw [h.oriented.timelike_iff (h.time_inner le), h.inner le]

theorem future_outer (ge : 0.5 ≤ rad y) (v : X 4) :
    Future (E.g y) (orient y) v ↔
      Future (E.pair .outer (cross .inner y)) dtCov ((jac (cross .inner) y).mv v) := /-impl-/ by
  rw [h.oriented.future_iff (h.time_pull ge), h.outer ge]
  exact future_pull

theorem timelike_outer (ge : 0.5 ≤ rad y) (v : X 4) :
    Timelike (E.g y) (orient y) v ↔
      Timelike (E.pair .outer (cross .inner y)) dtCov ((jac (cross .inner) y).mv v) := /-impl-/ by
  rw [h.oriented.timelike_iff (h.time_pull ge), h.outer ge]
  exact timelike_pull

/-- Orientation coherent even outside the point set locally. -/
theorem local_orient :
    ∀ᶠ z in 𝓝 y, Oriented (E.g z) (orient z) ∧ IsTime (E.g z) (orient z) (orient y) := /-impl-/ by
  rcases lt_or_ge (rad y) 0.5 with lt | ge
  · have l : rad y < 0.75 := lt.trans (by norm_num)
    have u : rad y < 1 := lt.trans (by norm_num)
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds l),
      h.eq_inner u, (h.good_inner u.le).eventually_temporal]
      with z l' e ht
    rw [orient_inner l.le, orient_inner l'.le, e]
    exact ⟨ht, Oriented.isTime ht⟩
  · have hc : ContinuousAt (fun z => jac (cross .inner) z 0) y :=
      (continuous_apply _).continuousAt.comp
        (jac_reg (k := 0) (cross_cAt (h.radial ge).1)).continuousAt
    have l : 0.45 < rad y := lt_of_lt_of_le (by norm_num) ge
    have ht := h.oriented.isTime_symm (h.time_row l.le)
    filter_upwards [h.eventually ge, continuous_rad.continuousAt.eventually (lt_mem_nhds l),
      (h.metric.reg.continuousAt.prodMk (hc.prodMk continuousAt_const)).eventually ht.eventually]
      with z hz l' htz
    exact ⟨hz.oriented, (hz.oriented.time_iff (hz.time_row l'.le)).mpr htz⟩

theorem local_timelike {v : X 4} (hv : Timelike (E.g y) (orient y) v) :
    ∀ᶠ z in 𝓝 y, Timelike (E.g z) (orient z) v := /-impl-/ by
  filter_upwards [h.local_orient,
    (h.metric.reg.continuousAt.prodMk continuousAt_const).eventually hv.eventually]
    with z hz hvz
  exact (hz.1.timelike_iff hz.2).mpr hvz

theorem ric_inner (lt : rad y < 1) : ric E.g y = ric (E.pair .inner) y := /-impl-/
  ric_congr (h.eq_inner lt)

theorem ric_outer (hk : 2 ≤ k) (gt : 0.5 < rad y) :
    ric E.g y = pullMetric (cross .inner) (ric (E.pair .outer)) y := /-impl-/ by
  have hr := h.radial gt.le
  rw [ric_congr (h.eq_outer gt)]
  exact ric_pull ((h.good_outer gt.le).metricAt.lower hk) (cross_cAt hr.1) (cross_det hr)

end UseAt

/-! ## Horizon -/

namespace Regular

variable (h : E.Regular)
include h

theorem useAt (hy : y ∈ zone) : E.UseAt 100 y := /-impl-/ ⟨h.good, hy⟩

theorem gap_cross (hy : rad y ∈ Ioo 0 1.5) :
    E.gap y = Cyl.gap E.horizon (cross .inner y) := /-impl-/ by
  rw [Cyl.gap, h.null.radial, ang_cross hy, rad_cross hy, gap, ite_eq_left hy.1, time_cross, cap]
  exact sub_right_comm ..

theorem cap_range {a : ℝ} (ha : a ≤ 0.49) (θ : X 3) :
    E.cap a θ ∈ Ioo 1.24 1.26 := /-impl-/ by
  have hh := h.null.range (X.cons a θ) (by rw [X.cons_zero]; exact ha)
  unfold cap
  exact ⟨lt_of_le_of_lt (by norm_num) (sub_lt_sub_left hh.2 _),
    (sub_lt_sub_left hh.1 _).trans_le (by norm_num)⟩

theorem gap_pos (ht : t y ≤ 0.49) (hr : rad y ≤ 1.24) : 0 < E.gap y := /-impl-/ by
  unfold gap
  split
  · exact sub_pos.mpr (hr.trans_lt (h.cap_range ht _).1)
  · exact zero_lt_one

theorem rad_lt (ht : t y ≤ 0.49) (hg : 0 ≤ E.gap y) : rad y < 1.26 := /-impl-/ by
  unfold gap at hg
  split at hg
  · exact (sub_nonneg.mp hg).trans_lt (h.cap_range ht _).2
  · rename_i hn
    exact (le_of_not_gt hn).trans_lt (by norm_num)

theorem gap_reg (ht : t y ≤ 0.49) (hr : 0 < rad y) : CAt 100 E.gap y := /-impl-/ by
  have hd : CAt ⊤ (ang ∘ X.tail) y :=
    (contDiffAt_ang (rad_pos.mp hr)).comp y X.contDiff_tail.contDiffAt
  have hp := X.contDiff_cons.contDiffAt.comp y ((t_reg hr).prodMk hd)
  have hh := h.null.reg (X.cons (t y) (ang (X.tail y)))
    (by rw [X.cons_zero]; exact ht)
    (by rw [rad_cons, len_ang (rad_pos.mp hr)]; exact zero_lt_one)
  have hc := hh.comp y (CAt.lower hp le_top)
  refine (((CAt.const (1.5 : ℝ)).sub hc).sub (rad_cAt hr)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hr)] with z hz
  exact ite_eq_left hz

/-- Local positivity despite lack of continuity at the center. -/
theorem eventually_gap_pos (ht : t y < 0.49) (hg : 0 < E.gap y) :
    ∀ᶠ z in 𝓝 y, 0 < E.gap z := /-impl-/ by
  rcases lt_or_ge (rad y) 1.24 with lt | ge
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds lt),
      continuous_t.continuousAt.eventually (gt_mem_nhds ht)] with z hr htz
    exact h.gap_pos htz.le hr.le
  · exact (h.gap_reg ht.le (lt_of_lt_of_le (by norm_num) ge)).continuousAt.eventually
      (lt_mem_nhds hg)

/-- Gap at the horizon: location bounds, regularity, null gradient. -/
theorem gap_null (hy : y ∈ zone) (hg : E.gap y = 0) :
    0 < y 0 ∧ 1.24 < rad y ∧ CAt 100 E.gap y ∧
    Lightlike (E.g y) (orient y) ((E.g y).inv.mv (fun i => pd i E.gap y)) := /-impl-/ by
  have ht := hy.2.1
  have hr : 1.24 < rad y :=
    lt_of_not_ge fun hn => (h.gap_pos ht.le hn).ne' hg
  have ge : 0.5 < rad y := lt_trans (by norm_num) hr
  have u := h.useAt hy
  have r := u.radial ge.le
  refine ⟨?_, hr, h.gap_reg ht.le r.1, ?_⟩
  · exact (sub_lt_self_iff (rad y)).mp (ht.trans (lt_trans (by norm_num) ge))
  -- Transport the gradient using the outer chart.
  have ne : E.gap =ᶠ[𝓝 y] Cyl.gap E.horizon ∘ cross .inner := by
    filter_upwards [continuous_rad.continuousAt.eventually (Ioo_mem_nhds r.1 r.2)]
      with z hz using h.gap_cross hz
  have px : 0 < rad (cross .inner y) := by rw [rad_cross r]; exact sub_pos.mpr r.2
  have hi := (zone_outer hy ge.le).2
  have hd : CAt 100 (Cyl.gap E.horizon) (cross .inner y) :=
    (rad_cAt px).sub (h.null.reg _ hi px)
  change Lightlike _ _ (gradVec E.g E.gap y)
  rw [u.oriented.lightlike_iff (u.time_pull ge.le), gradVec_congr (u.eq_outer ge) ne,
    gradVec_pull _ (hd.diff (by decide)) (cross_cAt r.1).diff1 (cross_det r),
    u.outer ge.le, pullMetric, lightlike_pull, pullVector, Mat.mv_inv_mv (cross_det r)]
  have hl := h.null.null _ hi ((h.gap_cross r).symm.trans hg)
  rw [normal, Side.sign, one_smul] at hl
  exact hl

/-! ## Regions through the horizon -/

theorem strip_sub_through : E.stripSet ⊆ E.throughSet := /-impl-/ by
  rintro y ⟨hy, ht, hg⟩
  have ht' : t y < 0.49 := ht.trans (by norm_num)
  exact ⟨⟨hy, ht', (h.rad_lt ht'.le hg).trans (by norm_num)⟩, hg⟩

theorem core_sub_domain : core ⊆ E.domain := /-impl-/ by
  rintro y ⟨hy, hr⟩
  have ht : t y ≤ 0.45 := (sub_le_self _ hy).trans hr
  exact ⟨hy, ht.trans_lt (by norm_num),
    h.gap_pos (ht.trans (by norm_num)) (hr.trans (by norm_num))⟩

theorem gap_closure (ht : t y ≤ 0.49) (hc : y ∈ closure E.throughSet) :
    0 ≤ E.gap y := /-impl-/ by
  rcases lt_or_ge (rad y) 1.24 with lt | ge
  · exact (h.gap_pos ht lt.le).le
  · have hr := h.gap_reg ht (lt_of_lt_of_le (by norm_num) ge)
    exact ge_of_tendsto_of_frequently hr.continuousAt
      ((mem_closure_iff_frequently.mp hc).mono fun _ hx => hx.2)

theorem through_closed : RelClosed zone E.throughSet := /-impl-/
  ⟨fun _ hy => hy.1, fun _ hy => ⟨hy.2, h.gap_closure hy.2.2.1.le hy.1⟩⟩

theorem domain_initial : X.cons 0 x ∈ E.domain ↔ x ∈ disc := /-impl-/ by
  have e : t (X.cons 0 x) = len x := by rw [t_cons, sub_zero]
  refine ⟨fun hy => e.ge.trans_lt hy.2.1, fun (hx : len x < _) => ?_⟩
  exact ⟨by rw [X.cons_zero], e.symm ▸ hx, h.gap_pos
    (by rw [e]; exact hx.le.trans (by norm_num))
    (by rw [rad_cons]; exact hx.le.trans (by norm_num))⟩

theorem strip_initial : X.cons 0 x ∈ E.stripSet ↔ x ∈ disc := /-impl-/ by
  refine ⟨fun hy => ?_, fun hx => E.domain_sub_strip (h.domain_initial.mpr hx)⟩
  have ht := hy.2.1
  rw [t_cons, sub_zero] at ht
  exact ht

theorem through_initial : X.cons 0 x ∈ E.throughSet ↔ len x < 0.49 := /-impl-/ by
  refine ⟨fun hy => zone_initial.mp hy.1, fun hx => ?_⟩
  have hy := zone_initial.mpr hx
  exact ⟨hy, (h.gap_pos hy.2.1.le (by rw [rad_cons]; exact hx.le.trans (by norm_num))).le⟩

theorem through_strict_open :
    RelOpen zone {y ∈ zone | 0 < E.gap y} := /-impl-/ by
  refine ⟨fun _ h => h.1, fun y hy => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (h.eventually_gap_pos hy.1.2.1 hy.2).filter_mono nhdsWithin_le_nhds]
    with z hz hg using ⟨hz, hg⟩

theorem zone_nhds_edge (hy : y ∈ zone) (hg : E.gap y = 0) : zone ∈ 𝓝 y := /-impl-/ by
  exact ((h.useAt hy).eventually
    (le_trans (by norm_num) (h.gap_null hy hg).2.1.le)).mono fun _ hz => hz.2

theorem through_thick : Thick E.throughSet := /-impl-/ by
  refine (thick_zone.relOpen h.through_strict_open).sandwich (fun _ hy => ⟨hy.1, hy.2.le⟩) ?_
  rintro y ⟨hy, hg⟩
  rcases hg.lt_or_eq with hp | he
  · exact subset_closure ⟨hy, hp⟩
  -- A local maximum at the edge would contradict the null gradient.
  rw [mem_closure_iff_frequently]
  intro hn
  have max : IsLocalMax E.gap y := by
    filter_upwards [h.zone_nhds_edge hy he.symm, hn] with z hz hn
    exact le_of_not_gt fun h => hn ⟨hz, he.le.trans_lt h⟩
  apply (h.gap_null hy he.symm).2.2.2.ne
  have zero : (fun i => pd i E.gap y) = 0 := by
    funext i
    rw [pd, max.fderiv_eq_zero]
    rfl
  rw [zero, Mat.mv_zero]

/-- Regularity on every thick subset of the zone, hence also beyond
the horizon. -/
theorem regular_sub {s : Set (X 4)} (hs : s ⊆ zone) (th : Thick s) (hk : k ≤ 100) :
    (ST.coord s E.g orient).Regular k := /-impl-/ by
  refine ST.regular_coord_iff.mpr ⟨th, fun y hy => (h.useAt (hs hy)).oriented, ?_, ?_⟩
  · exact COn.cNear fun y hy => (h.useAt (hs hy)).metric.reg.lower hk
  · intro y hy
    have hu := h.useAt (hs hy)
    exact ⟨_, (hu.local_timelike hu.oriented.isTime).filter_mono nhdsWithin_le_nhds⟩

theorem aux_regular : E.aux.Regular 40 := /-impl-/
  h.regular_sub Subset.rfl thick_zone (by decide)

theorem through_regular : E.through.Regular 40 := /-impl-/
  h.regular_sub h.through_closed.1 h.through_thick (by decide)

theorem strip_open : RelOpen E.throughSet E.stripSet := /-impl-/ by
  refine ⟨h.strip_sub_through, fun y hy => ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    continuous_t.continuousWithinAt.eventually (gt_mem_nhds hy.2.1)]
    with z hz ht using ⟨hz.1.1, ht, hz.2⟩

theorem strip_thick : Thick E.stripSet := /-impl-/
  h.through_thick.relOpen h.strip_open

theorem strip_regular : E.strip.Regular 40 := /-impl-/
  h.regular_sub (h.strip_sub_through.trans h.through_closed.1) h.strip_thick (by decide)

theorem domain_open : RelOpen zone E.domain := /-impl-/ by
  refine ⟨(E.domain_sub_strip.trans h.strip_sub_through).trans h.through_closed.1, fun y hy => ?_⟩
  have ht : t y < 0.49 := hy.2.1.trans (by norm_num)
  filter_upwards [self_mem_nhdsWithin,
    continuous_t.continuousWithinAt.eventually (gt_mem_nhds hy.2.1),
    (h.eventually_gap_pos ht hy.2.2).filter_mono nhdsWithin_le_nhds]
    with z hz ht hg using ⟨hz.1, ht, hg⟩

theorem pre_regular : E.pre.Regular 40 := /-impl-/
  h.regular_sub h.domain_open.1 (thick_zone.relOpen h.domain_open) (by decide)

/-! ## Through the boundary -/

section
variable {s : Set (X 4)}

theorem strict_iff (hs : RelOpen E.throughSet s) (hy : y ∈ s) (hg : 0 < E.gap y) :
    ∀ᶠ z in 𝓝 y, z ∈ s ↔ 0 ≤ z 0 := /-impl-/ by
  have hz := (hs.1 hy).1
  filter_upwards [zone_iff hz, h.eventually_gap_pos hz.2.1 hg,
    eventually_nhdsWithin_iff.mp (hs.2 y hy)]
    with z e hpos sub using
      ⟨fun hz => (hs.1 hz).1.1, fun h0 => sub ⟨e.mpr h0, hpos.le⟩⟩

theorem edge_iff (hs : RelOpen E.throughSet s) (hy : y ∈ s) (hg : E.gap y = 0) :
    ∀ᶠ z in 𝓝 y, z ∈ s ↔ 0 ≤ E.gap z := /-impl-/ by
  filter_upwards [h.zone_nhds_edge (hs.1 hy).1 hg, eventually_nhdsWithin_iff.mp (hs.2 y hy)]
    with z hz sub using ⟨fun h => (hs.1 h).2, fun h => sub ⟨hz, h⟩⟩

-- begin internal

private theorem panel_base (hs : RelOpen E.throughSet s) (hy : y ∈ s) (hz : y 0 = 0) :
    (ST.coord s E.g orient).BaseAt {z ∈ s | z 0 = 0} y := by
  have ht := (hs.1 hy).1.2.1
  have hr : rad y < 0.49 := by rwa [t, hz, sub_zero] at ht
  have gpos := h.gap_pos ht.le (hr.le.trans (by norm_num))
  refine ST.baseAt_coord (h.regular_sub (hs.1.trans h.through_closed.1)
    (h.through_thick.relOpen hs) (by decide))
    hy ⟨hy, hz⟩ (contDiff_apply ℝ ℝ 0).contDiffAt ?_ (h.strict_iff hs hy gpos) ?_
  · intro v hv hn
    have u := h.useAt (hs.1 hy).1
    have hh := u.time_inner (hr.le.trans (by norm_num))
    have hp := u.oriented.isTime_iff.mp hh v hv hn
    rw [dtCov_dot] at hp
    rw [(hasFDerivAt_apply 0 y).fderiv]
    exact hp
  · filter_upwards [self_mem_nhdsWithin] with z hz using ⟨And.right, And.intro hz⟩

-- end internal

/-- Outflowing edge (and spacelike initial face). This is local
geometry: we get the panel structure on any relatively open subset. -/
theorem panel (hs : RelOpen E.throughSet s) :
    (ST.coord s E.g orient).Panel {z ∈ s | z 0 = 0} {z ∈ s | E.gap z = 0} := /-impl-/ by
  have pos {y} (hy : y ∈ s) (hne : y ∉ {z ∈ s | E.gap z = 0}) :=
    (hs.1 hy).2.lt_of_ne' (fun e => hne ⟨hy, e⟩)
  refine
    { foot_sub := fun _ h => h.1
      edge_sub := fun _ h => h.1
      disjoint := Set.disjoint_left.mpr fun y h0 he =>
        (h.gap_null (hs.1 he.1).1 he.2).1.ne' h0.2
      baseAt := fun y hy => h.panel_base hs hy.1 hy.2
      offFoot := ⟨fun _ h => h.1, fun y hy => ?_⟩
      offEdge := ⟨fun _ h => h.1, fun y hy => ?_⟩
      edgeAt := fun y hy => ?_
      interior := fun y hy nf ne => ?_ }
  · have hn : y 0 ≠ 0 := fun e => hy.2 ⟨hy.1, e⟩
    filter_upwards [self_mem_nhdsWithin, (continuous_apply _).continuousWithinAt.eventually_ne hn]
      with z hz hn using ⟨hz, fun h => hn h.2⟩
  · filter_upwards [self_mem_nhdsWithin,
      (h.eventually_gap_pos (hs.1 hy.1).1.2.1 (pos hy.1 hy.2)).filter_mono nhdsWithin_le_nhds]
      with z hz hp using ⟨hz, fun h => hp.ne' h.2⟩
  · refine ST.edgeAt_coord (h.regular_sub (hs.1.trans h.through_closed.1)
      (h.through_thick.relOpen hs) (by decide)) hy.1 hy
      ((h.gap_null (hs.1 hy.1).1 hy.2).2.2.1.lower (by decide))
      (Eventually.of_forall fun _ hz => (h.gap_null (hs.1 hz.1).1 hz.2).2.2.2)
      (h.edge_iff hs hy.1 hy.2) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using ⟨And.right, And.intro hz⟩
  · have h0 := (hs.1 hy).1.1.lt_of_ne' (fun e => nf ⟨hy, e⟩)
    refine Atlas.interior_euclid.mpr (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [h.strict_iff hs hy (pos hy ne),
      (continuous_apply _).continuousAt.eventually (lt_mem_nhds h0)]
      with z e hz using e.mpr hz.le

end

theorem through_panel :
    E.through.Panel {y ∈ E.throughSet | y 0 = 0} {y ∈ E.throughSet | E.gap y = 0} := /-impl-/
  h.panel ⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin⟩

theorem strip_panel : E.strip.Panel (X.cons 0 '' disc) E.edge := /-impl-/ by
  have ef : X.cons 0 '' disc = {y ∈ E.stripSet | y 0 = 0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h.strip_initial.mpr hx, X.cons_zero _ _⟩
    · rintro ⟨hy, h0⟩
      have e := X.cons_tail y
      rw [h0] at e
      exact ⟨_, h.strip_initial.mp (e.symm ▸ hy), e⟩
  have ee : E.edge = {y ∈ E.stripSet | E.gap y = 0} :=
    Set.ext fun _ => ⟨fun hy => ⟨E.edge_sub_strip hy, hy.2.2⟩, fun hy => ⟨hy.1.1, hy.1.2.1, hy.2⟩⟩
  rw [ef, ee]
  exact h.panel h.strip_open

theorem data_pos (hx : len x ≤ 1) : (E.data.1 x).PosDef := /-impl-/ by
  change (pullMetric (X.cons 0) (E.pair .inner) x).PosDef
  rw [pullMetric_cons]
  have hy : X.cons 0 x ∈ slab (early .inner) :=
    ⟨by rwa [tube_mem, rad_cons], by rw [X.cons_zero]; exact le_refl (0 : ℝ)⟩
  exact (h.good.good _ _ hy).temporal.slice_posDef

end Regular

namespace Sound

variable {Λ : ℝ} {J : ℕ} (h : E.Sound Λ J)
include h

/-- Vacuum through the horizon. -/
theorem ric (hy : y ∈ E.throughSet) : StableAttractors.ric E.g y = Λ • E.g y := /-impl-/ by
  have u := h.useAt hy.1
  rcases lt_or_ge (rad y) 1 with lt | ge
  · rw [u.ric_inner lt, u.inner lt.le]
    exact h.vac .inner y ⟨lt.le, hy.1.1⟩ (fun e => nomatch e)
  · have gt : 0.5 < rad y := lt_of_lt_of_le (by norm_num) ge
    have hz : Through E.horizon .outer (cross .inner y) :=
      fun _ => (h.gap_cross (u.radial gt.le)) ▸ hy.2
    rw [u.ric_outer (by decide) gt, u.outer gt.le, pullMetric, pullMetric,
      h.vac _ _ (zone_outer hy.1 gt.le) hz, Mat.smul_pull]

/-- Level-J metric regularity even beyond the horizon. -/
theorem hAt (hJ : 100 ≤ J) (hy : y ∈ zone) : HAt J E.g y := /-impl-/ by
  have u := h.useAt hy
  rw [← hlAt_coe]
  rcases lt_or_ge (rad y) 1 with lt | ge
  · exact (hlAt_coe.mpr (h.regular .inner y ⟨lt.le, hy.1⟩)).congr (u.eq_inner lt)
  · have gt : 0.5 < rad y := lt_of_lt_of_le (by norm_num) ge
    have r := u.radial gt.le
    have hc : HLAt ((J : ℕ∞)+1) (cross .inner) y := hlAt_of_cAt <|
      (continuous_rad.continuousAt.eventually (lt_mem_nhds r.1)).mono fun _ hz => cross_cAt hz
    exact ((hlAt_coe.mpr (h.regular _ _ (zone_outer hy gt.le))).pullMetric hc
      (by norm_cast; omega) (cross_det r)).congr (u.eq_outer gt)

end Sound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab
