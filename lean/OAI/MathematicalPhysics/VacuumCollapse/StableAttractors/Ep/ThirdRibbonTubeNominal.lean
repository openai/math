module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSwitch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCross -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter

-- internal

/-!
# Stationary master chart, and reading nominal launches in either cylinder

The stationary reference metric (`baseMetric`) as seen
in the rail's nominal geometry (i.e., station rather than
plotted fields). We have master coordinates out to radius
strictly less than 1.5. Assemble using:
* inner station metric;
* past radius 0.75, the crossed outer station metric;
* on the seam a germ equality.

To follow a ray, translate or cross from either cylinder
to centered master coordinates (a `sweep`) with the induced
covector map. Cylindrical time runs comparably to nominal
trajectory time (`sweep_speed`: compare the clocks on unit-time
future directions).

Use `Sweep.Leg` in Traj.Geometry with `NominalGeometry`. The identity
`push_cross` enables following interior then exterior stationary pieces.
The identity `from_zoom` enables starting in a comoving piece.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

open scoped Price

open Ribbon Ribbon.Launch Wedge Cyl
open Filter Topology Set
open Ray (Phase event)

variable [Epoch]

public section
@[expose] section

abbrev baseMetric : ℋ GField := ER.tensor baseMaster

/-- Translation and crossing offset to the centered master coordinates. -/
def Rail.sweep [Cur] (A : Rail) (s : Side) : Sweep where
  F := match s with
    | .inner => fun x => x - A.c.offset
    | .outer => fun x => cross .outer x - A.c.offset
  H := station.wide s
  b := 0

end

/-- Exact statements on the station in both charts. -/
structure NominalGeometry [Cur] : Prop where
  inner (x : X 4) : rad x ≤ 1 → baseMetric =ᶠ[𝓝 x] station.wide .inner
  outer (x : X 4) : rad x ∈ Ico 0.5 1.5 →
    baseMetric =ᶠ[𝓝 x] pullMetric (cross .inner) (station.wide .outer)
  reg (x : X 4) : rad x < 1.5 → MetricAt 400 baseMetric x ∧
    Oriented (baseMetric x) (mix .inner x)
  echo : Cyl.Periodic baseMetric Δ
  chart (A : Rail) (x : X 4) : rad (A.nominal.C x) < 0.75 → A.nominal.Chart x
  sweep (A : Rail) (s : Side) (x : X 4) :
    rad x ≤ 1 → (s = .outer → 0 < rad x) →
    (A.sweep s).Reg A.nominal x
  speed (A : Rail) (s : Side) (t : ℝ) (z : Phase 3) :
    rad (event t z) ≤ 1 → (s = .outer → 0 < rad (event t z)) →
    (A.sweep s).speed A.nominal t z =
      mix s (event t z) ⬝ᵥ event 1 (Ray.rhs (station.wide s) 0 t z)
  -- Only stated for nonzero momentum (regular null propagation).
  push_cross (A : Rail) (s : Side) (t : ℝ) (z : Phase 3) :
    event t z ∈ over → z.2 ≠ 0 →
    (A.sweep s.other).push (cross s (event t z) 0) (crossPhase station.wide s t z) =
      (A.sweep s).push t z
  from_zoom (A : Rail) (a b : ℝ) (z : Phase 3) :
    let w := station.wideZoom.read A.c.center a z
    let t := b - A.c.center
    let p := Ray.flow (station.wide .inner) 0 a b z
    a = A.c.s.lo + A.c.center →
    Ray.Flows (station.wide .inner) 0 a b z →
    (∀ u ∈ uIcc a b, rad (event u (Ray.flow (station.wide .inner) 0 a u z)) < 0.75) →
    A.nominal.Deep t w ∧
    A.nominal.Z t w = station.wideZoom.read A.c.center b p ∧
    A.nominal.state t w = (A.sweep .inner).push b p

end

-- begin internal

namespace Master
open Station

open scoped Accelerate
attribute [local instance] Wheel.sb Wheel.ladder Wheel.ready'

lemma far [Wheel] : 400 ≤ (farLevel cfg : ℕ∞) := by
  norm_cast
  dsimp only [farLevel, cfg]
  have : Ladder := Wheel.ladder
  price

/-! Data on the installed station. -/

structure Basic [Cur] : Prop where
  good : station.Good
  wide_base : Cyl.Good (farLevel cfg) station.G
  winds : station.Winds
  rates_eq : station.v = rates
  period : station.L = Δ
  far : 400 ≤ (farLevel cfg : ℕ∞)
  pose : ∀ t, CAt 4 baseLoom.pose t ∧ (baseLoom.pose t).Valid

lemma basic [Wheel] : Ev Basic := by
  have pose : Ev (∀ t, CAt 4 baseLoom.pose t ∧ (baseLoom.pose t).Valid) := by
    refine Ev.forall_iff.mpr fun t => Ev.and_iff.mpr ⟨?_, (StationBounds.pose_safe t).mem⟩
    exact (StationBounds.pose t).uc 4 (by
      norm_cast
      dsimp only [nearLevel, cfg]
      have : Ladder := Wheel.ladder
      price)
  evt [Wheel.good, StationBounds.good, Wheel.winds, Wheel.vs, Wheel.period, pose] with g w d r p z
  exact ⟨g, w, d, r, p, far, z⟩

namespace Basic

variable [Cur] (h : Basic)
include h

lemma wide : Cyl.Good (farLevel cfg) station.wide :=
  CoreModel.wide_good h.wide_base h.good.pos h.good.geo.periodic

lemma temporal (s : Side) (x : X 4) : TemporalAt 400 (station.wide s) x := by
  have ht := CoreModel.wide_temporal h.wide_base h.good.pos h.good.geo.periodic s x
  exact ⟨ht.smooth.lower h.far, ht.eventually_temporal⟩

lemma inner_value {x : X 4} (hx : rad x ≤ 0.75) : baseMetric x = station.wide .inner x := by
  rw [CoreModel.wide_eq h.wide_base h.good.pos h.good.geo.periodic .inner
    (show x ∈ tube 1 from hx.trans (by norm_num))]
  change ER.unpack (baseMaster x) = _
  simp only [baseMaster, hx, ite_true]; rfl

lemma outer_value {x : X 4} (hl : 0.75 < rad x) (hu : rad x < 1.5) :
    baseMetric x = pullMetric (cross .inner) (station.wide .outer) x := by
  have hc : cross .inner x ∈ tube 1 := by
    rw [tube_mem, rad_cross (hx := ⟨by price, hu⟩)]; price
  change ER.unpack (baseMaster x) = _
  simp only [baseMaster, not_le.mpr hl, ite_false, pullMetric]
  rw [← CoreModel.wide_eq h.wide_base h.good.pos h.good.geo.periodic .outer hc]
  exact ER.unpack_pack_eq ((h.temporal ..).metricAt.isMetric.symm.pull _)

lemma seam {x : X 4} (hx : x ∈ over) : station.wide .inner =ᶠ[𝓝 x]
    pullMetric (cross .inner) (station.wide .outer) :=
  CoreModel.wide_pull_germ h.wide_base h.good.pos h.good.geo.periodic .inner hx

lemma inner (x : X 4) (hx : rad x ≤ 1) :
    baseMetric =ᶠ[𝓝 x] station.wide .inner := by
  by_cases hb : rad x < 0.75
  · filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hb)] with y hy
    exact h.inner_value hy.le
  have hu : rad x < 1.5 := by price
  filter_upwards [h.seam (x := x) ⟨by price, hx⟩,
    continuous_rad.continuousAt.eventually (gt_mem_nhds hu)] with y he hy
  exact (le_or_gt _ _).elim h.inner_value (fun h' => (h.outer_value h' hy).trans he.symm)

lemma outer (x : X 4) (hx : rad x ∈ Ico 0.5 1.5) :
    baseMetric =ᶠ[𝓝 x] pullMetric (cross .inner) (station.wide .outer) := by
  rcases le_or_gt (rad x) 1 with h' | h'
  · exact (h.inner x h').trans (h.seam ⟨hx.1, h'⟩)
  · filter_upwards [continuous_rad.continuousAt.eventually (Ioo_mem_nhds h' hx.2)] with y hy
    exact h.outer_value (lt_trans (by norm_num) hy.1) hy.2

lemma oriented (s : Side) (x : X 4) (hx : x ∈ tube 1) :
    Oriented (station.wide s x) (mix s x) :=
  (h.temporal s x).temporal.oriented (h.wide.mix_isTime s hx)

lemma reg (x : X 4) (hx : rad x < 1.5) :
    MetricAt 400 baseMetric x ∧ Oriented (baseMetric x) (mix .inner x) := by
  rcases le_or_gt (rad x) 1 with hr | hr
  · rw [(h.inner x hr).self_of_nhds]
    exact ⟨(h.temporal _ _).metricAt.congr (h.inner x hr), h.oriented .inner x hr⟩
  have he := h.outer x ⟨by price, hx⟩
  have hx' : rad x ∈ Ioo 0 1.5 := ⟨by price, hx⟩
  have hc : cross .inner x ∈ tube 1 := by rw [tube_mem, rad_cross hx']; price
  rw [he.self_of_nhds, ← mix_cross .inner hx']
  exact ⟨((h.temporal ..).metricAt.pull (cross_cAt hx'.1) (cross_det hx')).congr he,
    (h.oriented .outer _ hc).pull (cross_det hx')⟩

lemma periodic : Cyl.Periodic baseMetric Δ := by
  rw [← h.period]
  intro x
  change ER.unpack (baseMaster (echo .inner station.L x)) = ER.unpack (baseMaster x)
  unfold baseMaster
  rw [rad_echo]
  split
  · exact h.good.geo.periodic _ x
  rw [pullMetric, pullMetric, cross_echo, (h.good.geo.periodic _).echo, cross_jac_echo]

end Basic

/-! Switch derivatives for a sweep. -/

omit [Epoch] in
lemma jac_add (f : X 4 → X 4) (v x : X 4) :
    jac (fun y => f y + v) x = jac f x :=
  Mat.ext_mv fun w => by simp only [jac_mv, fderiv_add_const]

omit [Epoch] in
lemma jac_shift (x v : X 4) : jac (fun y => y + v) x = Mat.one 4 :=
  (jac_add id v x).trans (jac_id x)

omit [Epoch] in
lemma pull_shift (G : GField) (v : X 4) :
    pullMetric (fun x => x + v) G = fun x => G (x + v) := by
  ext x : 1
  simp [pullMetric, jac_shift]

omit [Epoch] in
lemma shift_ok (x v : X 4) {k : ℕ∞} : CAt k (fun y => y + v) x :=
  contDiffAt_id.add contDiffAt_const

omit [Epoch] in
lemma shifted {G : GField} {k : ℕ∞} {x v : X 4} (h : MetricAt k G (x + v)) :
    MetricAt k (fun y => G (y + v)) x := by
  rw [← pull_shift]
  exact MetricAt.pull (F := fun y => y + v) h (shift_ok _ _) (by simp [jac_shift])

section
variable [Cur]

lemma shifted_T (A : Rail) (x : X 4) :
    A.nominal.T x = mix .inner (x + A.c.offset) :=
  (mix_periodic .inner A.c.center x).symm

lemma shifted_G (A : Rail) :
    A.nominal.G = fun x => baseMetric (x + A.c.offset) := rfl

lemma sweep_in (A : Rail) (x : X 4) : jac (A.sweep .inner).F x = Mat.one 4 := by
  simp only [Rail.sweep, sub_eq_add_neg]
  exact jac_shift x _

lemma sweep_out (A : Rail) (x : X 4) : jac (A.sweep .outer).F x = jac (cross .outer) x := by
  simp only [Rail.sweep, sub_eq_add_neg]
  exact jac_add ..

lemma sweep_clock (A : Rail) (s : Side) (x : X 4) (hr : rad x ≤ 1)
    (hp : s = .outer → 0 < rad x) :
    (jac (A.sweep s).F x).tp.mv (A.nominal.T ((A.sweep s).F x)) = mix s x := by
  rw [shifted_T]
  cases s with
  | inner => rw [sweep_in]; simp [Rail.sweep]
  | outer =>
    rw [sweep_out]
    simp only [Rail.sweep, sub_add_cancel]
    exact mix_cross .outer ⟨hp rfl, by price⟩

lemma sweep_speed_eq (A : Rail) (s : Side) (t : ℝ) (z : Phase 3) (hr : rad (event t z) ≤ 1)
    (hp : s = .outer → 0 < rad (event t z)) :
    (A.sweep s).speed A.nominal t z =
      mix s (event t z) ⬝ᵥ event 1 (Ray.rhs (station.wide s) 0 t z) := by
  rw [← sweep_clock A s _ hr hp, dotProduct_comm, Mat.dot_tp_mv, jac_mv]; rfl

lemma Basic.cross_pull (h : Basic) (x : X 4) (hr : rad x ≤ 1) (hp : 0 < rad x) :
    pullMetric (cross .outer) baseMetric =ᶠ[𝓝 x] station.wide .outer := by
  have hx : rad x ∈ Ioo 0 1.5 := ⟨hp, by price⟩
  have hc : rad (cross .outer x) ∈ Ico 0.5 1.5 := by rw [rad_cross hx]; constructor <;> price
  filter_upwards [(cross_cAt (s := .outer) (k := 0) hp).continuousAt.eventually (h.outer _ hc),
    continuous_rad.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)] with y he hy
  rw [pullMetric, he]
  exact Cyl.cross_pull (s := .outer) hy _

lemma Basic.sweep (h : Basic) (A : Rail) (s : Side) (x : X 4) (hr : rad x ≤ 1)
    (hp : s = .outer → 0 < rad x) :
    (A.sweep s).Reg A.nominal x := by
  have hr' : rad ((A.sweep s).F x + A.c.offset) < 1.5 := by
    cases s
    · simp only [Rail.sweep, sub_add_cancel]; price
    · simp only [Rail.sweep, sub_add_cancel, rad_cross (hx := ⟨hp rfl, by price⟩)]; price [hp rfl]
  obtain ⟨gm, go⟩ := h.reg _ hr'
  refine ⟨?_, ?_, (h.temporal s x).of_le (by decide), CAt.const _, ?_,
    shifted (gm.lower (by decide)), mix_reg .inner _, ?_⟩
  · cases s
    · simpa [Rail.sweep, sub_eq_add_neg] using shift_ok (k := 3) x (-A.c.offset)
    · exact (cross_cAt (s := .outer) (hp rfl)).sub (CAt.const _)
  · cases s
    · rw [sweep_in]; simp
    · rw [sweep_out]
      exact cross_det ⟨hp rfl, by price⟩
  · cases s
    · filter_upwards [h.inner _ hr] with y he
      rw [pullMetric, sweep_in, shifted_G]
      simp [Rail.sweep, he]
    · filter_upwards [h.cross_pull _ hr (hp rfl)] with y he
      rw [pullMetric, sweep_out, shifted_G]
      simpa [Rail.sweep, pullMetric] using he
  · rw [shifted_T]
    exact go

lemma push_inner (A : Rail) (t : ℝ) (z : Phase 3) :
    (A.sweep .inner).push t z =
      (event t z - A.c.offset, Ray.momentum (station.wide .inner) 0 t z) := by
  simp only [Sweep.push, sweep_in]
  simp [Rail.sweep]

lemma push_outer (A : Rail) (t : ℝ) (z : Phase 3) :
    (A.sweep .outer).push t z =
      (cross .outer (event t z) - A.c.offset,
       (jac (cross .outer) (event t z)).inv.tp.mv (Ray.momentum (station.wide .outer) 0 t z)) := by
  simp only [Sweep.push, sweep_out]; rfl

lemma Basic.push_cross (h : Basic) (A : Rail) (s : Side) (t : ℝ) (z : Phase 3)
    (hx : event t z ∈ over) :
    (A.sweep s.other).push (crossTime s t z) (crossPhase station.wide s t z) =
      (A.sweep s).push t z := by
  have hr := over_rad hx
  cases s
  · simp only [Side.other, push_inner, push_outer, event_crossPhase]
    rw [show cross .outer _ = _ from cross_cross (s := .inner) hr,
      ← show (jac (cross .inner) _).inv = jac (cross .outer) _ from cross_inv hr,
      Mat.inv_inv (cross_det hr), ← h.wide.crossPhase_momentum .inner hx]
    rfl
  · simp only [Side.other, push_inner, push_outer, event_crossPhase]
    rw [← h.wide.crossPhase_momentum .outer hx,
      Mat.tp_inv, Mat.inv_mv_mv (by rw [Mat.det_tp]; exact cross_det hr)]
    rfl
end

/-! Early chart. -/

namespace Basic

variable [Cur] (h : Basic) (A : Rail)

lemma C_def : A.nominal.C = Source.chart (nomLoom.center A.c.center).pose ∘ com focus rates 0 := rfl

include h

lemma pose_reg (t : ℝ) : CAt 4 (nomLoom.center A.c.center).pose t :=
  ContDiffAt.comp t (g := baseLoom.pose) (f := fun z => z + A.c.center)
    (h.pose _).1 (contDiffAt_id.add contDiffAt_const)

lemma valid (t : ℝ) : ((nomLoom.center A.c.center).pose t).Valid :=
  (h.pose _).2

lemma fwd_reg (x : X 4) : CAt 4 A.nominal.C x := by
  rw [C_def]
  refine ContDiffAt.comp _ (Source.chart_reg (h.pose_reg A _) (h.valid ..))
    ((com_reg _ _ _ _).lower le_top)

lemma back_reg (x : X 4) : CAt 4 (A.unmap nomLoom) x := by
  unfold Rail.unmap Loom.back
  exact ContDiffAt.comp _ ((uncom_reg _ _ _ _).lower le_top)
    (Source.unchart_reg (h.pose_reg A _) (h.valid ..))

lemma left : A.unmap nomLoom ∘ A.nominal.C = id := by
  funext x
  simp only [Rail.unmap, C_def, Loom.back, Function.comp_apply, id_eq]
  rw [Source.unchart_chart (h.valid ..), uncom_com]

lemma right : A.nominal.C ∘ A.unmap nomLoom = id := by
  funext x
  simp only [Rail.unmap, C_def, Loom.back, Function.comp_apply, id_eq]
  rw [com_uncom, Source.chart_unchart (h.valid ..)]

lemma C_chart (x : X 4) : Ray.ChartAt 3 A.nominal.C x :=
  ⟨h.fwd_reg A x, Eventually.of_forall (by simp [C_def]),
    jac_left_det ((h.back_reg A _).diff (by decide)) ((h.fwd_reg A x).diff (by decide))
      (h.left A).eventuallyEq⟩

lemma b_chart (x : X 4) : Ray.ChartAt 2 (A.unmap nomLoom) x :=
  ⟨(h.back_reg A x).lower (by decide), Eventually.of_forall (by simp [Rail.unmap, Loom.back]),
    jac_left_det ((h.fwd_reg A _).diff (by decide)) ((h.back_reg A x).diff (by decide))
      (h.right A).eventuallyEq⟩

lemma pull_back : pullMetric (A.unmap nomLoom) A.nominal.moving = A.nominal.G := by
  funext x
  have eq := jac_left_inv ((h.fwd_reg A _).diff (by decide))
    ((h.back_reg A x).diff (by decide)) (h.right A).eventuallyEq
  have er : A.nominal.C (A.unmap nomLoom x) = x := congrFun (h.right A) x
  simp only [moving, pullMetric, er, ← Mat.pull_mm, eq, Mat.pull_one]

lemma temporal_master (x : X 4) (hx : rad x ≤ 1) : TemporalAt 3 A.nominal.G x := by
  have hxr : rad (x + A.c.offset) ≤ 1 := by
    change rad (echo .inner A.c.center x) ≤ _
    rw [rad_echo]; exact hx
  have ht := ((h.temporal _ _).congr (h.inner _ hxr)).of_le (by decide : 3 ≤ (400 : ℕ∞))
  have hs := shift_ok x A.c.offset (k := 3)
  exact ⟨ht.smooth.comp (f := fun y => y + A.c.offset) x hs,
    hs.continuousAt.eventually ht.eventually_temporal⟩

lemma chart (x : X 4) (hx : rad (A.nominal.C x) < 0.75) :
    A.nominal.Chart x := by
  have c := h.C_chart A x
  refine ⟨c.reg, c.det, c.time, h.temporal_master A _ (by price), ?_⟩
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact mix_inner hy.le

lemma cot_read (s : ℝ) : Ray.cot (A.unmap nomLoom) s =
    station.wideZoom.read A.c.center (s + A.c.center) := by
  change _ = station.zoom.read _ _
  rw [← h.winds.charted.cot_read]
  change _ = Ray.cot (uncom focus station.v _ ∘ nomLoom.back) _
  rw [h.rates_eq]
  unfold Ray.cot
  congr 1
  funext x
  simp only [Ray.slice, Function.comp_apply, X.cons_add_time]
  simpa [Case.offset] using congrArg X.tail (A.unmap_center nomLoom (X.cons s x)).symm

lemma cot_emit (t : ℝ) (p : Phase 3) :
    Ray.cot A.nominal.C t (Ray.cot (A.unmap nomLoom) t p) = p := by
  rw [← (h.b_chart A _).cot_comp ((h.C_chart _ _).of_le (by decide)),
      h.right, Ray.cot_id]

lemma event_emit (t : ℝ) (p : Phase 3) :
    A.nominal.C (event t (Ray.cot (A.unmap nomLoom) t p)) = event t p := by
  rw [← (h.C_chart A _).event_cot, h.cot_emit]

lemma push (t : ℝ) (p : Phase 3) (hr : rad (event t p) ≤ 1) :
    A.nominal.push t (Ray.cot (A.unmap nomLoom) t p) =
      (event t p, Ray.momentum A.nominal.G 0 t p) := by
  have c := h.C_chart A (event t (Ray.cot (A.unmap nomLoom) t p))
  have g := (h.temporal_master A _ hr).temporal
  rw [← h.event_emit A] at g
  have e := c.momentum_pull g 0
  simp only [h.cot_emit] at e
  change Ray.momentum A.nominal.moving 0 _ _ = _ at e
  simp only [Launch.push, h.event_emit, e, Mat.tp_inv,
    Mat.inv_mv_mv (by rw [Mat.det_tp]; exact c.det)]

lemma absolute (a b : ℝ) (z : Phase 3)
    (hf : Ray.Flows (station.wide .inner) 0 a b z)
    (hr : ∀ u ∈ uIcc a b, rad (event u (Ray.flow (station.wide .inner) 0 a u z)) < 0.75) :
    Ray.Flows baseMetric 0 a b z ∧ Ray.flow baseMetric 0 a b z =
      Ray.flow (station.wide .inner) 0 a b z := by
  obtain ⟨g, e, _⟩ := (hf.eventually_congr (G' := baseMetric) (μ' := 0) fun u hu =>
    ⟨(h.inner _ ((hr u hu).le.trans (by norm_num))).symm, .rfl⟩).self_of_nhds
  exact ⟨g, e.symm⟩

lemma starts (t : ℝ) (z : Phase 3)
    (hf : Ray.Flows (station.wide .inner) 0 (A.nominal.lo + A.c.center) (t + A.c.center) z)
    (hr : ∀ u ∈ uIcc (A.nominal.lo + A.c.center) (t + A.c.center),
      rad (event u (Ray.flow (station.wide .inner) 0 (A.nominal.lo + A.c.center) u z)) < 0.75) :
    let p := Ray.flow (station.wide .inner) 0 (A.nominal.lo + A.c.center) (t + A.c.center) z
    let w := Ray.cot (A.unmap nomLoom) A.nominal.lo z
    Ray.Flows A.nominal.moving 0 A.nominal.lo t w ∧
      A.nominal.Z t w = Ray.cot (A.unmap nomLoom) t p ∧
      A.nominal.Chart (event t (A.nominal.Z t w)) ∧
      A.nominal.push t (A.nominal.Z t w) = (A.sweep .inner).push (t + A.c.center) p := by
  intro p w
  -- Station to master; then factor out time translation.
  obtain ⟨f, e⟩ := h.absolute _ _ _ hf hr
  have eq (x : X 4) : baseMetric (x + X.cons A.c.center 0) = A.nominal.G x := rfl
  have ez (x : X 4) : (0 : X 4 → ℝ) (x + X.cons A.c.center 0) = (0 : X 4 → ℝ) x := rfl
  have ep := Ray.flow_translate eq ez A.nominal.lo t z
  have ef := Ray.flows_translate eq ez (s := A.nominal.lo) (t := t) (z := z)
  rw [show ((0, 0) : Phase 3) = 0 from rfl] at ep ef
  rw [add_zero, e, add_zero] at ep
  rw [add_zero] at ef
  -- Change to centered comoving.
  obtain ⟨f, run⟩ : Ray.Flows A.nominal.moving 0 A.nominal.lo t w ∧
      A.nominal.Z t w = Ray.cot (A.unmap nomLoom) t p := by
    have launch := ef.mp f
    rw [show p = _ from ep]
    rw [← h.pull_back A] at launch ⊢
    exact launch.map_cot_null fun _ _ => h.b_chart _ _
  refine ⟨f, run, ?_⟩
  rw [run]
  have hr' : rad (event (t + A.c.center) p) < 0.75 := hr _ right_mem_uIcc
  have he : event t p + X.cons A.c.center 0 = event (t + A.c.center) p :=
    (X.cons_add_time ..).symm
  have hr'' : rad (event t p) < 0.75 := by
    rw [← he] at hr'
    simpa only [show rad (event t p + _) = _ from rad_echo .inner A.c.center _] using hr'
  refine ⟨h.chart A _ (by rw [h.event_emit]; exact hr''), ?_⟩
  rw [h.push A _ _ (by price only [hr'']), push_inner, Ray.momentum, Ray.momentum, ← eq, he,
    (h.inner _ (hr'.le.trans (by norm_num))).self_of_nhds, ← he]
  simp [Case.offset]

end Basic

lemma Basic.toNominal [Cur] (h : Basic) : NominalGeometry where
  inner := h.inner
  outer := h.outer
  reg := h.reg
  echo := h.periodic
  chart := h.chart
  sweep := h.sweep
  speed := sweep_speed_eq
  push_cross A s t z hx _ := h.push_cross A s t z hx
  from_zoom A a b z := by
    obtain ⟨t, rfl⟩ : ∃ t, b = t + A.c.center := ⟨_, (sub_add_cancel b _).symm⟩
    rw [add_sub_cancel_right]
    dsimp only
    rintro rfl hf hr
    change Ray.Flows _ _ (A.nominal.lo + _) _ _ at hf
    rw [show A.c.s.lo = A.nominal.lo from rfl, ← h.cot_read, ← h.cot_read]
    obtain ⟨f, e, _, push⟩ := h.starts A t z hf hr
    have deep : A.nominal.Deep t (Ray.cot (A.unmap nomLoom) A.nominal.lo z) := by
      refine ⟨f, fun u hu => ?_⟩
      have hu' : u + A.c.center ∈ uIcc (A.nominal.lo + A.c.center) (t + A.c.center) := by
        rw [mem_uIcc] at hu ⊢
        price only [hu]
      exact (h.starts A u z (hf.mono hu') (fun v hv =>
        hr v (uIcc_subset_uIcc left_mem_uIcc hu' hv))).2.2.1
    exact ⟨deep, e, deep.push.trans push⟩

/-! Compact ranges by recentering. -/

variable [Wheel]

lemma recenter (s : Side) {R : ℝ} (x : ℋ (X 4)) (hx : Ev (rad x ≤ R)) :
    ∃ (n : ℋ ℤ) (y : X 4), rad y ≤ R ∧ Cv (x + X.cons (n * Δ) 0) y ∧
      CvJet ⊤ (mix s) x (mix s) y := by
  have hp : 0 < Δ := Wheel.flatPeriod ▸ Wheel.fg.pos
  obtain ⟨n, _, y, hy, cy⟩ := (PeriodCompact.tube hp R).slip_cv hx
  exact ⟨n, y, hy.1, cy, (CvJet.fixed (mix_reg s y) cy).of_slip (.all (mix_periodic _ _))⟩

lemma flatTemporal (s : Side) (x : X 4) : Temporal (flatStation.wide s x) :=
  (CoreModel.wide_temporal StationBounds.flat_good Wheel.fg.pos Wheel.fg.geo.periodic s x).temporal

lemma flatWide : Cyl.Good (farLevel cfg) flatStation.wide :=
  CoreModel.wide_good StationBounds.flat_good Wheel.fg.pos Wheel.fg.geo.periodic

lemma flatMix (s : Side) (x : X 4) (hx : rad x ≤ 1) :
    Oriented (flatStation.wide s x) (mix s x) :=
  (flatTemporal s x).oriented (flatWide.mix_isTime s hx)

lemma baseCv {x : ℋ (X 4)} {y : X 4} (cx : Cv x y) (hr : rad y < 1.5) :
    ∃ G : GField, Oriented (G y) (mix .inner y) ∧ CvJet 400 baseMetric x G y := by
  by_cases hy : rad y < 1
  · refine ⟨_, flatMix .inner y hy.le, ((StationBounds.wide_cv .inner _ _ cx).lower far).congr
      ?_ (EventuallyEq.refl _ _)⟩
    evt [basic, cx.ev (continuous_rad.continuousAt.eventually (gt_mem_nhds hy))] with h hx
    exact h.inner x hx.le
  have hb : rad y ∈ Ioo 0.5 1.5 := ⟨by price, hr⟩
  have hby : rad y ∈ Ioo 0 1.5 := ⟨by price, hr⟩
  have gr : rad (cross .inner y) ≤ 1 := by rw [rad_cross hby]; price
  refine ⟨pullMetric (cross .inner) (flatStation.wide .outer), ?_, ?_⟩
  · rw [← mix_cross .inner hby]
    exact (flatMix .outer _ gr).pull (cross_det hby)
  · have rc (k : ℕ∞) : CAt k (cross .inner) y := cross_cAt hby.1
    have cj := CvJet.fixed (rc 400) cx
    have cj' := CvJet.fixed (jac_reg (k := 400) (rc _)) cx
    have w := (StationBounds.wide_cv .outer _ _ cj.val).lower far
    have z := ((CvJet.comp (f₀ := cross .inner) (f := cross .inner) w cj).prodMk cj').smooth
      (Mat.smooth_pull.contDiffAt.of_le (by decide))
    refine z.congr ?_ (EventuallyEq.refl _ _)
    evt [basic, cx.ev (continuous_rad.continuousAt.eventually (Ioo_mem_nhds hb.1 hb.2))] with h hx
    exact h.outer x ⟨hx.1.le, hx.2⟩

structure Compact (x : ℋ (X 4)) : Prop where
  metric : ordinary.Sym 400 baseMetric x 1 1
  clock : ordinary.Sym ⊤ (mix .inner) x 1 1
  range : ∃ g v, Oriented g v ∧ Cv (baseMetric x) g ∧ Cv (mix .inner x) v

lemma compact {x : ℋ (X 4)} {R : ℝ} (hR : R < 1.5) (hx : Ev (rad x ≤ R)) :
    Compact x := by
  obtain ⟨n, y, hy, cy, m⟩ := recenter .inner x hx
  obtain ⟨G, go, g⟩ := baseCv cy (hy.trans_lt hR)
  replace g := g.of_slip (basic.mono fun h => h.periodic)
  exact ⟨g.sym, m.sym, _, _, go, g.val, m.val⟩

lemma clockCv (s : Side) {x : ℋ (X 4)} (hx : Ev (rad x ≤ 1)) :
    ∃ g v, Temporal g ∧ IsTime g dtCov v ∧ Cv (station.wide s x) g ∧ Cv (mix s x) v := by
  obtain ⟨n, y, hy, cy, m⟩ := recenter s x hx
  refine ⟨_, _, flatTemporal s y, flatWide.mix_isTime s hy,
    ((StationBounds.wide_cv s _ _ cy).of_slip ?_).val, m.val⟩
  evt [basic] with h
  rw [← h.period]
  exact CoreModel.wide_periodic h.wide_base h.good.pos h.good.geo.periodic s

open Gauge

def Speeds [Cur] (s : Side) (c : ℝ) :=
  ∀ (x u : X 4), rad x ≤ 1 → Future (station.wide s x) dtCov u → u 0 = 1 →
    mix s x ⬝ᵥ u ∈ Icc c⁻¹ c

lemma speeds_big (s : Side) (c : ℋ ℝ) (hc : ¬ordinary.Dom c 1) (hc' : Ev (1 ≤ c)) :
    Ev (Speeds s c) := by
  unfold Speeds
  refine Ev.forall_iff.mpr fun x => Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hx =>
    Ev.imp_iff.mpr fun hu => Ev.imp_iff.mpr fun h0 => ?_
  obtain ⟨g, v, t, m, cg, cv⟩ := clockCv s hx
  have ct : Cv (station.wide s x, dtCov) (g, (dtCov : X 4)) := cg.prodMk_nhds cv_const
  have du : ordinary.Dom u 1 := by
    obtain ⟨B, _, h⟩ := t.norm_le
    refine (Dom.const B).mono_left ?_
    evt [ct.ev h, hu, h0] with h hu h0
    have hh := h u hu
    simp only [dtCov_dot, h0, mul_one] at hh
    exact hh.trans (le_abs_self _)
  obtain ⟨_, cu⟩ := du.exists_cv
  have ds : ordinary.Dom (mix s x ⬝ᵥ u) 1 := by
    have cvu : Cv (mix s x, u) _ := cv.prodMk_nhds cu
    exact (cvu.post (continuous_fst.dotProduct continuous_snd).continuousAt).dom
  obtain ⟨B, hp, h⟩ := t.norm_le_time m
  have cp : Cv (station.wide s x, (dtCov : X 4), mix s x) _ :=
    cg.prodMk_nhds (cv_const.prodMk_nhds cv)
  evt [cp.ev h, hu, h0, ds.factor_big hc, (Dom.const B).factor_big hc, hc'] with h hu h0 ds db hc'
  have low := norm_le_pi_norm u 0
  have bd : ‖u‖ ≤ B * (mix s x ⬝ᵥ u) := h u hu
  rw [h0] at low
  constructor
  · price only [db, hc', bd, low, hp]
  · price only [ds, hc']

end Master

open Master Gauge
attribute [local instance] Steering.wheel

-- end internal

public section

theorem nominalGeometry [Steering] : Ev NominalGeometry := /-impl-/
  Master.basic.mono fun h => h.toNominal

theorem sweep_speed [Steering] : ∃ c : ℝ, 0 < c ∧
    Ev (∀ (A : Rail) (s : Side) (t : ℝ) (z : Phase 3),
      rad (event t z) ≤ 1 → (s = .outer → 0 < rad (event t z)) → z.2 ≠ 0 →
      (A.sweep s).speed A.nominal t z ∈ Icc c c⁻¹) := /-impl-/ by
  obtain ⟨c, ⟨D, hd⟩, hc⟩ := Dom.underspill (G := ordinary)
    (p := fun c => Speeds .inner c ∧ Speeds .outer c) (fun c h p =>
      (speeds_big .inner c h p).and (speeds_big .outer c h p))
  refine ⟨(max 1 D)⁻¹, by positivity, ?_⟩
  evt [hd, hc, basic] with hd hc h
  intro A s t z hr hp hz
  rw [sweep_speed_eq A s t z hr hp, inv_inv]
  have speed : Speeds s c := by cases s; exact hc.2.1; exact hc.2.2
  apply Icc_subset_Icc (a₁ := c⁻¹) (b₁ := c)
  · price [hc.1]
  · price
  exact speed _ _ hr
    (Ray.good_null.mpr ⟨(h.temporal ..).of_le (by decide), hz⟩).lightlike.future rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
