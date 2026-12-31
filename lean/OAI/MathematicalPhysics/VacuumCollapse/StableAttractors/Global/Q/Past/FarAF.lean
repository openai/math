module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past.FarTail
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Iso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Scale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DataScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalDataJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spatial infinity of the reference solution ([V] Q4.5 / Q5)

Apply the Schwarzschild asymptotics from `Tail` to get asymptotic flatness `af`
of the slice data from our reference metric. We use scaled static
charts around the slice at infinity. In them we compare with the
isotropic Schwarzschild metric (using the coordinate calculation
from `Isotropic`). Then we compare slice data directly in these charts,
so we need only compute the data for a time-independent, block diagonal
metric instead of doing a coordinate tensor expansion.

All asymptotic statements here on length-scaled patches (scale D → ∞).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

/-! ## Slice coordinates -/

/-- The candidate exterior in terms of the reference world parameters and metric. -/
def exterior (w T M : ℝ) (g : X 4 → Mat 4) : Exterior :=
  ⟨w, T, g, M / 2, Iso.V (M, 0), Iso.T (M, 0)⟩

variable {D : ℋ ℝ}

lemma ev_pos (hd : Follows D atTop) : Ev (0 < D) := hd.ev (eventually_gt_atTop 0)

lemma cv_params (M) (hd : Follows D atTop) : Cv (Iso.params M D) 0 := by
  have hl : Cv (Real.log D / D) 0 :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hd
  have h : Cv (M / D * Real.log D) 0 := by
    simpa only [mul_zero, ← mul_div_assoc, ← div_mul_eq_mul_div] using hl.const_mul M
  exact (div_cv hd M).prodMk_nhds h

/-- Scale limits of the slice functions `V` and `T` (the `coords` condition for `exterior`). -/
lemma coords (M) {r : ℋ ℝ} {r₀ : ℝ} (hd : Follows D atTop) (hc : Cv r r₀) (hr : 0 < r₀) :
    CvJet 3000 (fun s => D * Iso.V (M, 0) (D * s)) r (fun s => 2 / s) r₀ ∧
      CvJet 3000 (fun s => Iso.T (M, 0) (D * s) / D) r id r₀ := by
  have h₁ := Iso.valid_zero hr
  have h₂ := Iso.rad_zero hr
  have cv := (cv_params M hd).prodMk_nhds hc
  have j := (CvJet.const (cv_params M hd)).prodMk (CvJet.id (k := 3000) hc)
  constructor
  · refine (j.smooth (h₁.reg_V.lower le_top)).congr ?_
      ((lt_mem_nhds hr).mono fun _ hs => (Iso.V_zero hs).symm)
    evt [ev_pos hd, cv.eventually h₁.local_valid] with h hv
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hv.local_valid]
      with s hs using Iso.V_mul h M hs
  · refine (j.smooth (h₂.reg_T.lower le_top)).congr ?_
      (Eventually.of_forall fun s => (Iso.T_zero s).symm)
    evt [ev_pos hd, cv.eventually h₂.local_rad] with h hv
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hv.local_rad]
      with s hs
    exact (div_eq_iff h.ne').mpr ((Iso.T_mul h M hs).trans (mul_comm _ _))

/-! ## From state asymptotics to metric asymptotics -/

open DN

def Lift (z : X 4) (p : Shell) : Prop :=
  p.1 = (ret z, uncY z) ∧ ‖p.2‖ = 1 ∧ project p = z

def quadrant := base (Iio 0 ×ˢ Ici 0)

lemma dense_quad : quadrant ⊆ closure (interior quadrant) := by
  refine base_dense (fun _ hp => hp.1) ?_
  rw [interior_prod_eq, interior_Ici, interior_Iio, closure_prod_eq, closure_Iio, closure_Ioi]
  exact Set.prod_mono Iio_subset_Iic_self Subset.rfl

variable {s : Set Plane} {V : DN.Field} {w T M : ℝ} {g : X 4 → Mat 4}

namespace MetricWorld

variable (h : MetricWorld s V w T M g)
include h

lemma base_local {z : X 4} (hz : z ∈ base s) :
    ∀ᶠ x in 𝓝 z, 0 ≤ uncY x → x ∈ base s := by
  have hu := (h.region.2 _ hz).1
  exact (Opt.continuous_ret.continuousAt.prodMk
    (Opt.differentiableAt_uncY hu).continuousAt).eventually (h.rel hz)

omit h in
lemma zoom_mem {s : Set Plane} {d : ℝ} (hd : 0 < d) (z : X 4) :
    zoom d z ∈ base s ↔ zoomPlane d (ret z, uncY z) ∈ s := by
  simp [base, zoomPlane, ret_zoom hd, uncY_zoom hd]

lemma pulled_reg {d : ℝ} {z : X 4} (hz : zoom d z ∈ base s) :
    CAt 4000 (pullMetric (zoom d) g) z := by
  have hz' := zoom_slice_reg d z
  exact ((hz'.lower le_top).thenPost (h.dn _ hz).metric.reg).pull
    (jac_reg (hz'.lower le_top))

/-- Compute the conformal metric in a zoom chart from the rescaled DN state.
In a neighborhood relative to the quadrant; thus enough also to determine jets. -/
lemma pulled_metric {d : ℝ} (hd : 0 < d)
    {z : X 4} (hz : zoom d z ∈ base s) {σ : X 4 → Shell} (hs : ∀ᶠ x in 𝓝 z, Lift x (σ x)) :
    (fun x => metric (σ x) (rescale d V (σ x))) =ᶠ[𝓝[quadrant] z] pullMetric (zoom d) g := by
  have matches' := h.metrics.rescale hd h.sol (t := zoomPlane d ⁻¹' s) (fun _ => id)
    (fun p hp => neg_of_mul_neg_right (h.region.2 _ hp).1 hd.le)
  filter_upwards [self_mem_nhdsWithin, hs.filter_mono nhdsWithin_le_nhds,
    ((zoom_diff d z).continuousAt.eventually (h.base_local hz)).filter_mono nhdsWithin_le_nhds]
    with x hx hs hm
  have hx' : (σ x).1 ∈ zoomPlane d ⁻¹' s := by
    rw [hs.1]
    exact (zoom_mem hd x).mp (hm (by rw [uncY_zoom hd]; exact div_nonneg hx.2 hd.le))
  exact (matches' (σ x) ⟨hx', hs.2.1⟩).symm.trans (congrArg _ hs.2.2)

/-- Quadratic Schwarzschild match and limit optical form for conformal metric.
Compare using a regular local choice of quaternion lift σ in the zoom chart. -/
lemma pulled_twin (hd : Follows D atTop)
    {z : ℋ (X 4)} {z₀ : X 4} (hc : Cv z z₀) (hu : ret z₀ < 0) (hy : Ev (0 ≤ uncY z)) :
    ∃ σ : X 4 → Shell,
      (∀ᶠ x in 𝓝 z₀, Lift x (σ x)) ∧ Ev (zoom D z ∈ base s) ∧
      Twin 4000 ((D⁻¹) ^ 2) (pullMetric (zoom D) g)
        (fun x => metric (σ x) (Schwarz.field (M / D) (σ x))) z z ∧
      ∃ h₀, Cv (pullMetric (zoom D) g z) h₀ ∧ Opt.Form z₀ h₀ := by
  obtain ⟨σ, hr, hs⟩ := project_local hu
  change ∀ᶠ x in 𝓝 z₀, Lift x (σ x) at hs
  have hs₀ := hs.self_of_nhds
  have hu₀ : (σ z₀).1.1 < 0 := by rw [hs₀.1]; exact hu
  have hok : Schwarz.Ok (0, (σ z₀).1) := by
    have hy₀ := (hc.post (Opt.differentiableAt_uncY hu).continuousAt).mem_closed
      isClosed_Ici hy
    rw [hs₀.1]
    exact ok_past hu.le hy₀
  have cv := hc.post hr.continuousAt
  obtain ⟨hz, tw⟩ := h.asym hd cv hu₀ (by
    evt [hc.ev hs, hy] with hs hy
    exact ⟨by rw [hs.1]; exact hy, hs.2.1⟩)
  have hb : Ev (zoom D z ∈ base s) := by
    evt [hc.ev hs, ev_pos hd, hz] with hs hd hz
    rw [zoom_mem hd, ← hs.1]
    exact hz.1
  -- Metric match via the smooth formula in the lifted frame.
  have ts := Twin.fixed (k := 4000) (ε := (D⁻¹) ^ 2) σ (Close.refl hc) hc (hr.lower le_top)
  have cv₂ : Cv (σ z, Schwarz.field (M / D) (σ z)) (σ z₀, Schwarz.field 0 (σ z₀)) :=
    cv.prodMk_nhds (schwarz_cv M hd cv hok)
  have mr := metric_reg _ _ hu₀ hs₀.2.1 (schwarz_det hok)
  have tm := (ts.prod (tw.comp ts)).smooth (fun p : Shell × State => metric p.1 p.2)
    cv₂ (mr.lower le_top)
  -- Replace left twin by actual pullback metric using one-sided agreement.
  have tm' := twin_replace tm (w := pullMetric (zoom D) g)
    (hb.mono fun hb => h.pulled_reg hb) quadrant
    (by evt [hc.ev (Opt.ev_ret_neg hu), hy] with hx hy; exact dense_quad ⟨hx, hy⟩)
    (by evt [ev_pos hd, hb, hc.ev hs.eventually_nhds] with hd hb hs; exact h.pulled_metric hd hb hs)
  have cv₃ := Cv.post cv₂ mr.continuousAt
  have cv₄ := tm'.val.left cv₃
  refine ⟨σ, hs, hb, tm', _, cv₄, ?_⟩
  have f := metric_form _ _ hu₀ hs₀.2.1 (schwarz_det hok)
  rw [hs₀.2.2] at f
  exact f

lemma tail (hd : Follows D atTop)
    {z : ℋ (X 4)} {z₀ : X 4} (hc : Cv z z₀) (hu : ret z₀ < 0) (hy : Ev (z 0 ∈ Icc (-6) 0)) :
    OB 3000 (pullMetric (zoom D) g) z 1 ∧
      ∃ h₀, Cv (pullMetric (zoom D) g z) h₀ ∧ Opt.Form z₀ h₀ := by
  obtain ⟨_, _, _, tw, form⟩ := h.pulled_twin hd hc hu
    (hy.mono fun hy => div_nonneg_of_nonpos hy.2 (Opt.ret_nonpos _))
  exact ⟨(tw.lower (m := 3000) (by decide)).ob, form⟩

end MetricWorld

/-! ## Match in static charts -/

section

variable {k : ℕ} {ε : ℋ ℝ} {x : ℋ (X 4)} {g₁ g₂ : ℋ (X 4 → Mat 4)}

lemma twin_pull {f : ℋ (X 4 → X 4)}
    (hg : Twin k ε g₁ g₂ (f x) (f x))
    (hf : Twin (k + 1) ε f f x x) :
    Twin k ε (pullMetric f g₁) (pullMetric f g₂) x x := by
  have t : Twin k ε (jac f) (jac f) x x :=
    hf.deriv.lin Mat.clmEquiv.symm.toContinuousLinearMap
  exact ((hg.comp (hf.lower (by omega))).prod t).smooth_all
    (fun p : Mat 4 × Mat 4 => p.1.pull p.2) (fun _ => CAt.pull contDiffAt_fst contDiffAt_snd)

lemma twin_phys {x₀ : X 4} (hc : Cv x x₀) (hu : ret x₀ < 0) (hy : 0 < uncY x₀)
    (hg : Twin k ε g₁ g₂ x x) :
    Twin k ε (Opt.phys g₁) (Opt.phys g₂) x x := by
  have t := Twin.fixed (k := k) (ε := ε) (fun z => (uncY z)⁻¹ ^ 2)
    (Close.refl hc) hc (((Opt.contDiffAt_uncY hu).inv hy.ne').pow 2)
  exact (t.prod hg).smooth_all (fun p : ℝ × Mat 4 => p.1 • p.2)
    (fun _ => contDiffAt_fst.smul contDiffAt_snd)

end

/-- Static coordinate map with inputs pre-scaled. Only near the slice and on the tail. -/
def chart (M d : ℝ) := zoom d ∘ Iso.iso (Iso.params M d)

/-- Rescaled physical metric in the static chart (not claiming that it is static). -/
def static (g : X 4 → Mat 4) (M d : ℝ) : X 4 → Mat 4 :=
  (d ^ 2)⁻¹ • pullMetric (chart M d) (Opt.phys g)

section

variable {d : ℝ} {x : X 4} (hd : 0 < d) (hx : Iso.Good (Iso.params M d) x)
include hx

lemma iso_reg : CAt ⊤ (Iso.iso (Iso.params M d)) x :=
  CAt.thenPost (show CAt ⊤ (fun z => (Iso.params M d, z)) x
    from contDiffAt_const.prodMk contDiffAt_id) hx.reg_iso

lemma chart_reg : CAt ⊤ (chart M d) x :=
  (iso_reg hx).thenPost (zoom_slice_reg d _)

lemma chart_pos : 0 < (jac (chart M d) x).mv (X.cons 1 0) 0 := by
  rw [chart, jac_comp (zoom_diff d _) ((iso_reg hx).differentiableAt (by simp)),
    Mat.mm_mv, jac_zoom_mv, zoom_zero]
  exact hx.time_pos

include hd

lemma chart_y : 0 < uncY (chart M d x) := by
  rw [chart, Function.comp_apply, uncY_zoom hd, hx.uncY_iso]
  exact div_pos hx.y_pos hd

lemma static_eq (g) :
    static g M d x =
      pullMetric (Iso.iso (Iso.params M d)) (Opt.phys (pullMetric (zoom d) g)) x := by
  rw [phys_zoom hd, scaled, pullMetric, Pi.smul_apply, Mat.smul_pull, pullMetric,
    static, chart, Pi.smul_apply, pullMetric,
    jac_comp (zoom_diff d _) ((iso_reg hx).differentiableAt (by simp)), Mat.pull_mm]
  rfl

end

namespace MetricWorld

variable (h : MetricWorld s V w T M g)
include h

/-- In the static chart: match with isotropic Schwarzschild. -/
lemma match_static (hd : Follows D atTop)
    {x : ℋ (X 4)} {x₀ : X 4} (hc : Cv x x₀) (hx : Iso.Good 0 x₀) :
    Ev (Iso.Good (Iso.params M D) x ∧ chart M D x ∈ base s) ∧
    Twin 3000 ((D⁻¹) ^ 2) (static g M D) (Iso.G (Iso.params M D)) x x := by
  have cv := (cv_params M hd).prodMk_nhds hc
  have hi : Cv (Iso.iso (Iso.params M D) x) (Iso.iso 0 x₀) :=
    Cv.post cv hx.reg_iso.continuousAt
  have hu : ret (Iso.iso 0 x₀) < 0 := by rw [hx.ret_iso]; exact hx.u_neg
  have hy : 0 < uncY (Iso.iso 0 x₀) := by rw [hx.uncY_iso]; exact hx.y_pos
  obtain ⟨σ, hs, hb, tw, _⟩ := h.pulled_twin hd hi hu
    ((hi.post (Opt.differentiableAt_uncY hu).continuousAt).ev (le_mem_nhds hy))
  have hg := Cv.ev cv hx.local_good
  refine ⟨hg.and hb, ?_⟩
  have ti := freeze (ε := (D⁻¹) ^ 2) (k := 3000 + 1)
    (fun p : Iso.Params × X 4 => Iso.iso p.1 p.2)
    (cv_params M hd) hc (hx.reg_iso.lower le_top)
  have tp := twin_pull ((twin_phys hi hu hy tw).lower (m := 3000) (by decide)) ti
  -- These pullbacks compute to `static` and `Iso.G` locally.
  refine tp.congr ?_ ?_
  · evt [ev_pos hd, hg] with hd hg
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hg.local_good]
      with z hz using static_eq hd hz g
  · evt [hg, hi.ev hs.eventually_nhds] with hg hs
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually hg.local_good,
      (iso_reg hg).continuousAt.eventually hs] with z hz hs
    exact (hz.pull σ hs).symm

omit h in
lemma cv_iso (M) (hd : Follows D atTop)
    {x : ℋ (X 4)} {x₀ : X 4} (hc : Cv x x₀) (hx : Iso.Good 0 x₀) :
    Cv (Iso.G (Iso.params M D) x) (StableAttractors.mink 3) := by
  rw [← Iso.G_zero x₀]
  exact Cv.post ((cv_params M hd).prodMk_nhds hc) hx.reg_G.continuousAt

lemma phys_ok {z} (hz : z ∈ base s) (hy : 0 < uncY z) :
    Temporal (Opt.phys g z) ∧ MetricAt 1 (Opt.phys g) z := by
  have a := h.dn z hz
  have t := (a.form.phys hy).temporal hy
  refine ⟨t, ⟨?_, ?_, t.lorentz.det⟩⟩
  · exact (((Opt.contDiffAt_uncY a.form.ret_neg).inv hy.ne').pow 2).smul
      (a.metric.reg.lower (by decide))
  · filter_upwards [a.metric.symm] with x hx using hx.smul _

/-- Good time orientation, by convergence to Minkowski. -/
lemma temporal_static (hd : Follows D atTop)
    {x : ℋ (X 4)} {x₀ : X 4} (hc : Cv x x₀) (hx : Iso.Good 0 x₀) :
    Ev (Temporal (static g M D x) ∧ Timelike (static g M D x) dtCov (X.cons 1 0)) := by
  obtain ⟨hb, tw⟩ := h.match_static hd hc hx
  have cv := tw.val.left (cv_iso M hd hc hx)
  have ht : Timelike (StableAttractors.mink 3) dtCov (X.cons 1 0) :=
    (mink_timelike _).mpr (by simp)
  evt [ev_pos hd, hb, cv.ev (temporal_mink 3).eventually,
    (cv.prodMk_nhds cv_const).eventually ht.eventually] with hd hb ho ht
  have ht' := (h.phys_ok hb.2 (chart_y hd hb.1)).1
  exact ⟨ho ((ht'.lorentz.symm.pull _).smul _), ht⟩

end MetricWorld

/-! ## Return data from the static chart -/

section

variable {d : ℝ} (hd : 0 < d) {x : X 3}
include hd

/-- The AF slice in these charts is just t = 0. -/
lemma slice_eq (hx : Iso.Good (Iso.params M d) (X.cons 0 x)) :
    (exterior w T M g).slice (d • x) = chart M d (X.cons 0 x) := by
  have ha : ang (d • x) = ang x := by
    simp only [ang, len_smul, abs_of_pos hd, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hd.ne', mul_one]
  have hr := hx.toRad
  rw [Iso.radius_cons] at hr
  have hv : Iso.Valid (Iso.params M d) (Iso.T (Iso.params M d) (len x)) := by
    simpa [Iso.adv] using hx.valid
  simp only [Exterior.slice, exterior, len_smul, abs_of_pos hd, ha, Iso.T_mul hd M hr,
    chart, Function.comp_apply, Iso.iso, zoom_basic hd.ne', Opt.dir, X.tail_cons,
    Iso.u, Iso.y, Iso.adv, X.cons_zero, Iso.radius_cons, zero_add, zero_sub, mul_neg]
  congr 1
  exact (eq_div_iff hd.ne').mpr ((mul_comm _ d).trans (Iso.V_mul hd M hv))

/-- Compatibility of time orientations: use image of coordinate time vector to test. -/
lemma chart_future {x : X 4} (hx : Iso.Good (Iso.params M d) x)
    (ho : Temporal (static g M d x))
    (ho' : Temporal (Opt.phys g (chart M d x)))
    (ht : Timelike (static g M d x) dtCov (X.cons 1 0))
    (v) (hv : Future (static g M d x) dtCov v) :
    Future (Opt.phys g (chart M d x)) dtCov ((jac (chart M d) x).mv v) := by
  have hp : 0 < (d ^ 2)⁻¹ := by positivity
  have eq (v w) : (static g M d x).bil v w =
      (d ^ 2)⁻¹ * (Opt.phys g (chart M d x)).bil
        ((jac (chart M d) x).mv v) ((jac (chart M d) x).mv w) := by
    rw [static, Pi.smul_apply, pullMetric, Mat.smul_bil, Mat.pull_bil, smul_eq_mul]
  apply ho'.future_of_le (u := (jac (chart M d) x).mv (X.cons 1 0))
  · exact ⟨neg_of_mul_neg_right (by rw [← eq]; exact ht.1) hp.le,
      by rw [dtCov_dot]; exact chart_pos hx⟩
  · rw [← mul_le_mul_iff_right₀ hp, mul_zero, ← eq]
    exact hv.1
  · rw [← mul_le_mul_iff_right₀ hp, mul_zero, ← eq]
    exact ho.bil_nonpos ht.future hv

omit hd in
lemma time_slice_reg (x : X 3) : CAt ⊤ (X.cons 0) x := by
  unfold CAt
  fun_prop

/-- The scaled data from `exterior` can thus be computed as ordinary
constant-time data in the static chart. -/
lemma MetricWorld.data_eq (h : MetricWorld s V w T M g)
    (hx : Iso.Good (Iso.params M d) (X.cons 0 x))
    (hb : chart M d (X.cons 0 x) ∈ base s)
    (ho : Temporal (static g M d (X.cons 0 x)))
    (ht : Timelike (static g M d (X.cons 0 x)) dtCov (X.cons 1 0)) :
    (rescaleData d (exterior w T M g).data).eval x =
      Loc.data (static g M d) 0 x := by
  obtain ⟨ho', hg'⟩ := h.phys_ok hb (chart_y hd hx)
  rw [← induced_cons ho]
  refine induced_scaled_chart hd ?_ EventuallyEq.rfl ((chart_reg hx).lower le_top)
    ((time_slice_reg x).lower le_top) hg' ho ho' (chart_future hd hx ho ho' ht)
    (by rw [pullMetric_cons]; exact ho.slice_posDef)
  filter_upwards [(continuousAt_const.prodMk (time_slice_reg x).continuousAt).eventually
    hx.local_good] with z hz using slice_eq hd hz

end

variable {x : ℋ (X 3)} {x₀ : X 3}

/-- Quadratic match to time-symmetric model data. Apply the data formulas as
a smooth function of metric first jet to the twins from `match_static`. -/
lemma MetricWorld.data_twin (h : MetricWorld s V w T M g)
    (hd : Follows D atTop) (hc : Cv x x₀) (hx : 0 < len x₀) :
    Twin 2000 ((D⁻¹) ^ 2) (rescaleData D (exterior w T M g).data).eval
      (fun y => (Iso.spatial (Iso.params M D) (len y), 0)) x x := by
  obtain ⟨f, hr, he⟩ := Loc.data_jet
  have hs := time_slice_reg x₀
  have cv := hc.post hs.continuousAt
  have hx₀ := Iso.good_zero hx
  have tw := (h.match_static hd cv hx₀).2.lower (m := 2000 + 1) (by decide)
  have tp := (tw.lower (m := 2000) (by decide)).prod tw.deriv
  obtain ⟨a, -, ha⟩ := tw.deriv.val.cv
  have tj := tp.smooth f ((MetricWorld.cv_iso M hd cv hx₀).prodMk_nhds ha)
    ((hr _ (temporal_mink 3)).lower le_top)
  -- Restrict to slice; identify the data locally by `data_eq` and explicit `Iso.G` data.
  refine (tj.comp (Twin.fixed (X.cons 0) (Close.refl hc) hc (hs.lower le_top))).congr
    (Spillover.germ ?_ hc) (Spillover.germ ?_ hc)
  · intro y hy
    have cy := hy.post hs.continuousAt
    evt [(h.match_static hd cy hx₀).1, h.temporal_static hd cy hx₀, ev_pos hd] with hb ht hd
    exact (h.data_eq hd hb.1 hb.2 ht.1 ht.2).trans (he _ _ _ ht.1)
  · intro y hy
    evt [(h.match_static hd (hy.post hs.continuousAt) hx₀).1] with hb
    exact hb.1.data.symm.trans (he _ _ _ hb.1.G_temporal)

/-- Coefficient to absorb the higher-order terms of the isotropic spatial factor
`(1 + λ a)^4`; λ = 1/D. -/
def correction (M : ℝ) (p : ℝ × X 3) : Mat 3 × Mat 3 :=
  let a := M / (4 * len p.2)
  ((a ^ 2 * (6 + 4 * p.1 * a + (p.1 * a) ^ 2)) • Mat.one 3, 0)

lemma correction_reg (M) (hx : 0 < len x₀) : CAt ⊤ (correction M) (0, x₀) := by
  have hn := len_pos.mp hx
  unfold CAt correction
  fun_prop (disch := first | exact hn | exact mul_ne_zero (by norm_num) hx.ne')

lemma correction_eq {d : ℝ} (hd : 0 < d) (M : ℝ) (y : X 3) :
    (d⁻¹) ^ 2 • correction M (d⁻¹, y) =
      (Iso.spatial (Iso.params M d) (len y) -
        (1 + 2 * (M / 2) / len (d • y)) • Mat.one 3, 0) := by
  rw [correction]
  apply Prod.ext
  · dsimp only [Prod.smul_fst]
    rw [smul_smul, Iso.spatial, ← sub_smul, len_smul, abs_of_pos hd]
    congr 1
    simp only [Iso.B, Iso.μ, Iso.params, div_eq_mul_inv, mul_inv_rev]
    ring
  · exact smul_zero _

lemma MetricWorld.af (h : MetricWorld s V w T M g)
    (hd : Follows D atTop) (hc : Cv x x₀) (hx : 0 < len x₀) :
    OB 2000 ((exterior w T M g).errors D) x ((D ^ 2)⁻¹) := by
  simp only [← inv_pow]
  have corr := freeze_small (k := 2000) _ (quad_cv hd) (inv_cv hd) hc
    ((correction_reg M hx).lower le_top)
  refine ((h.data_twin hd hc hx).error.add corr).congr ?_
  evt [ev_pos hd] with hd
  apply Eventually.of_forall
  intro y
  simp only [correction_eq hd, Exterior.errors, CData.eval, rescaleData, Prod.mk_sub_mk,
    Prod.mk_add_mk, sub_zero, add_zero, sub_add_sub_cancel]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Past
