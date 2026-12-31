module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CalLaunchPoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Launch splice readiness

The loss/cost function of the splice can depend on its local witness.
Freeze it at the generic station, to obtain a function standard at the
generic year level. This permits launching the splice at the working
station, paying for any required standard precision at the seam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.LaunchPoint

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

section
open SmoothBranching.Extensions

open Ultra Stab Launch PDE Cyl Constraint Coord
open _root_.Filter
open scoped Matrix.Norms.Elementwise

abbrev metricI (s : Site) := pullback (place .i) (met s.g)
abbrev data (s : Site) := sliceData (metricI s) 0

variable [SiteCore] [SiteData]

lemma sliced {env : Env} {s : Site} (h : SiteGood env true s)
    {x} (hx : rad (sp x) ≤ 0.14) : Sliced (metricI s x) := by
  rw [metricI, ← exp_back]
  exact (h.header.base.sliced_i hx).smul (Real.exp_pos _)

/-- Vacuum on the physical region met by a suitable chamber disk. -/
def vacuum : Prop :=
  ∀ {env : Env} {s : Site}, SiteGood env true s →
    ∀ x, rad (sp x) ≤ 0.14 → ricci (met s.g) (ofI x) = 0

lemma patch [HeaderWorld] [KID_API] [CurvatureAPI] [SecondAPI]
    (hv : vacuum)
    {env : Env} {s : Site} (h : SiteGood env true s)
    (hj : 49 ≤ env.farm.j) : SplicePatch (data s) := by
  have phys (x : V 4) : IsMetricAt 49 (met s.g) (ofI x) :=
    ⟨(h.header.cd_met (place_ne .i x)).of_le (by exact_mod_cast hj),
      .of_forall (met_symm _), (h.header.base.good _ (place_ne .i x)).det_ne⟩
  have base (x : V 4) : IsMetricAt 49 (metricI s) x :=
    (phys x).pullback (contDiff_ofI.contDiffAt.of_le (by decide)) (jac_place_det .i x)
  have sl (x : V 3) (hx : x ∈ protoCore) : Sliced (metricI s (tx 0 x)) :=
    sliced h (by
      rw [sp_tx]
      exact (show rad x < 0.1323 from hx).le.trans (by norm_num))
  refine ⟨fun x hx => (contDiffAt_sliceData (base _) (sl x hx)).contDiffWithinAt,
    fun x hx => validAt_sliceData ((base _).of_le (by decide)) (sl x hx), ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : V 3, rad x = 0.1315 :=
    ⟨(0.1315 : ℝ) • dir 1, by rw [rad_smul, rad_dir one_ne_zero]; norm_num⟩
  have distOK (y : V 3) (hy : ‖y - x‖ < 0.00001) :
      0.131 < rad y ∧ rad y < 0.132 := by
    have hr : √(3 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have a := (abs_rad_sub_rad_le y x).trans ((rad_le _).trans
      (mul_le_mul (by simpa using hr) hy.le (norm_nonneg _) (by norm_num)))
    rw [hx, abs_le] at a
    constructor <;> linarith only [a]
  have bx (z) (hz : z ∈ Metric.ball (tx 0 x) 0.00001) : rad (sp z) ≤ 0.14 := by
    rw [Metric.mem_ball, dist_eq_norm_sub] at hz
    have a := (norm_sp_le _).trans_lt hz
    rw [sp_sub, sp_tx] at a
    exact (distOK _ a).2.le.trans (by norm_num)
  refine ⟨Metric.ball x 0.00001, ⟨x, Metric.mem_ball_self (by norm_num)⟩, Metric.isOpen_ball,
    fun y hy => distOK y (by rwa [← dist_eq_norm_sub]), KID_API.witness_of_wBall
      ⟨by norm_num, by norm_num⟩ (fun z _ => (base z).of_le (by decide))
      (fun z hz => sliced h (bx z hz)) ?_ (h.header.wards.overlap _ _ hx)⟩
  intro z hz
  change ricci (pullback ofI (met s.g)) z = _
  rw [((phys z).of_le (by decide)).ricci_pullback
    (contDiff_ofI.contDiffAt.of_le (by decide)) (jac_place_det .i z)]
  simp [pullback, pull, hv h z (bx z hz)]

variable [Bench] [Scope] [Venue]

open Stab.Venue (site)

lemma near {env : Env} {s : Station} {L : Stream} (h : SurfaceAt env s L)
    (hj : 49 ≤ env.farm.j) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in L, CBall 9 protoCore (data (site x.1) - data (site s)) δ := by
  have ht : TendsCOn 9 L (fun x => data (site x.1)) (data (site s)) {y | rad y ≤ 0.14} := by
    intro y hy
    refine TendsCAt.sliceData ?_ tendsto_const_nhds (sliced h.good (by rwa [sp_tx]))
    have eq (t : Site) : metricI t = fun z => Real.exp (2 * scaleLog .i z) • back .i t.g z :=
      funext fun _ => (exp_back ..).symm
    simp only [eq]
    have hback := tendsCOn_back (by decide)
      (h.g.of_le (show 10 ≤ _ by exact_mod_cast (le_trans (by decide : 10 ≤ 49) hj))) .i
    exact (((contDiff_const.mul (contDiff_scaleLog .i)).exp.contDiffAt.of_le
      (by decide)).tendsCAt).smul (hback _ (Set.mem_univ _))
  have a := ht.shrinks_cBall_sub le_rfl (isCompact_rad_le _)
  filter_upwards [a δ hδ] with x hx
  exact hx.restrict fun y hy => (show rad y < 0.1323 from hy).le.trans (by norm_num)

omit [SiteCore] [SiteData] [Bench] [Scope] [Venue] in
lemma costs [GaugeLaw] :
    ∃ (δ : Data → ℝ) (cost : Data → ℕ → ℕ → ℕ → ℕ), ∀ w, SplicePatch w →
      0 < δ w ∧ ∀ [Target] [BaseStation] [BiGauge] [BiSeries] [Interior.Scene],
        SpliceWitness (sliceData BaseStation.gi 0) →
        CBall 9 protoCore (sliceData BaseStation.gi 0 - w) (δ w) →
        SeamLow → ∀ {D}, SeamHigh D (cost w Interior.Scene.j0 Interior.Scene.q D) →
        ReadyToSplice := by
  choose! δ hδ c hc using fun w hw => @GaugeLaw.launch _ w hw
  exact ⟨δ, c, fun w hw => ⟨hδ w hw, @hc w hw⟩⟩

variable [Stock] [Device] [Program] [CoreSeed] [Channel] [Target]

/-- A launch cost rule at the working station, standard even one level earlier. -/
public theorem seam_rule [HeaderWorld] [KID_API] [CurvatureAPI] [SecondAPI]
    [StockOK] [ChannelOK] [SurfaceChannel] [GaugeLaw] [EAlg.GeometryAPI] [SiteBridge]
    {b : Hy BaseStation}
    (hbase : Ev (@BaseStation.gi b = pullback (place .i) (met (site working).g))) :
    ∃ cost : Hy (ℕ → ℕ → ℕ → ℕ), Std Param.YY cost ∧ Ev (fun [_] => @SeamRule _ b cost) := by
  have hv : vacuum := by
    intro env s h x hx
    apply h.heart.dwells.reg.ricci
    refine ⟨ofI_ne x, lt_of_not_ge fun hlat => ?_⟩
    have hh := (le_lat_ofI (radiusAt_half.le.trans (by norm_num))).mp hlat
    exact (not_le_of_gt (by norm_num)) (hh.trans hx)
  have hj : Ev (49 ≤ labEnv.farm.j) := by
    filter_upwards [(Std.const 0).lt_giant (show 0 < 20 by decide)] with i hi
    change 49 ≤ 101 * giant 20
    omega
  let w : Hy Data := data (site generic)
  have sw : Std Param.YY w := StockOK.std_generic.map fun s => data (site s)
  have hp : Ev (SplicePatch w) := by
    filter_upwards [SurfaceChannel.now, hj] with i h hj using patch hv h.good hj
  obtain ⟨δ, cost, hc⟩ := costs
  have hclose : Ev (CBall 9 protoCore (data (site working) - w) (δ w)) := by
    apply (ChannelOK.current_near tiny_baseReq).ev
      (sw.map fun u x => CBall 9 protoCore (data (site x.1) - u) (δ u))
    filter_upwards [SurfaceChannel.now, hj, hp] with i h hj hp using near h hj (hc w hp).1
  refine ⟨_, sw.map cost, ?_⟩
  filter_upwards [hp, hclose, hbase, SurfaceChannel.later, hj] with
    i hp hclose hbase later hj
  intro gauge series scene hlow D high
  refine @(hc w hp).2 _ b gauge series scene ?_ ?_ hlow D high
  · rw [hbase]
    exact (patch hv later.good hj).witness
  · rwa [hbase]

variable [Running] [ELog] [ILog]

public theorem proved [HeaderWorld] [KID_API] [CurvatureAPI] [SecondAPI] [EAlg.GeometryAPI]
    [StockOK] [ChannelOK] [SurfaceChannel] [GaugeLaw] [IReport] [Fork] [CPU.Annual] [ESeal]
    [SiteBridge] :
    LaunchPoint := by
  have hbase : Ev (@BaseStation.gi ELog.base = metricI (site working)) := by
    filter_upwards [ESeal.ev] with i h
    rw [@Stamp.base ELog.base ELog.issue ELog.gauge ELog.core ELog.pin _ _ _ _ _ _ _ h]
    exact station_gi ..
  obtain ⟨cost, sc, rule⟩ := seam_rule hbase
  obtain ⟨D, sD, high⟩ := IReport.high
  specialize high (cost ILog.scene.j0 ILog.scene.q D) (by ustd [sc, IReport.j0, IReport.q, sD])
  constructor
  filter_upwards [IReport.ev, rule, high] with i hlow rule high
  exact @rule ELog.gauge ILog.series ILog.scene
    (@ReadyI.seam _ ⟨Param.cal, inferInstance⟩ ELog.base ELog.issue ELog.gauge ILog.series ILog.scene ILog.service hlow) D high

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.LaunchPoint.proved

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.LaunchPoint
