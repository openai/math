module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelFieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPipeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelNewsSide
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WeightCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCottonDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSamples
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Spatial-end model asymptotics: chamber estimates

Part of the incoming realization upgrade; see the interfaces in Model.

In y coordinates show that the metric is suitable for propagating a
divided Weyl estimate (cf. the `FieldAPI` hypothesis):

* regular on the late sector, including its boundary;
* radical on scri is radial;
* metric decays to sufficient order in C¹ through
  the boundary, and through all derivatives interior;
* scaled divided-Weyl jets are bounded in the spacelike exterior wedge.

For the last point also estimate the scale function there. Costs are
relative to a small scale d; to estimate jets in a spatial annulus of
radius ~ d we use zoom coordinates x = y / d.

Then pass to physical exterior coordinates (inversion), allowing
a small boost B. In these coordinates x the zoom is v = d x.
Compare the metric to flat, using the estimates already obtained
and the conformality with respect to η. And compare curvature to
the proposed leading model: in the interior we're Ricci-flat so
can compute curvature by Weyl conformal covariance. Thus it's
controlled by propagation of the divided Weyl asymptotics.
This gives the estimates used in gauge adjustment.

See `Test` (wedges in zoom coordinates of either kind), `Span`
(test in the physical coordinates that respects wedges),
`Across.curvature` (exact identity relating curvature and divided
Weyl), `Span.error` (model comparison, after propagation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Pipe

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix
noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Cartan Ultra

open SmoothBranching.Extensions
open scoped SmoothAt TensorRing.Gen Ultra.Auction

variable {r : Rig}

/-! ## Radiality on scri -/

section

variable (hr : r.Good) {y : V 4}
include hr

theorem yTime (hy : y ∈ sector r.wall r.cap) : 0 < late y :=
  sub_pos.mpr <| lt_of_le_of_lt hy.2 hr.cap_lt

theorem yBuffer (hy : y ∈ sector r.wall r.cap) : y ∈ r.buffer :=
  hr.sector_subset <| hr.sector_wall hy

/-- On radial lines the y-chart transition is radial (affine
reparametrization through the corner). -/
theorem jac_radial (hy : y ∈ sector r.wall r.cap) :
    jacmat r.YZ y *ᵥ y = (-gap y / late y) • r.YZ y := by
  have hn := (yTime hr hy).ne'
  have e : (fun t : ℝ => r.YZ (t • y)) =ᶠ[𝓝 1]
      fun t => ((topTime - t * gap y) / late y) • r.YZ y := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with t ht
    rw [Rig.YZ, Rig.YZ]
    rw [late, gap_smul ht.le, sp_smul, smul_smul, ← tx_smul, smul_smul, div_mul_cancel₀ _ hn,
      mul_comm t (gap y), ← div_div, div_mul_cancel₀ _ ht.ne']
  have h : HasDerivAt (fun t : ℝ => t • y) y 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const y
  have df := ((hr.cd_YZ y (yBuffer hr hy)).differentiableAt (by decide)).hasFDerivAt
  rw [jacmat_mulVec]
  apply (df.comp_hasDerivAt_of_eq _ h (one_smul _ _).symm).unique
  apply HasDerivAt.congr_of_eventuallyEq _ e
  apply HasDerivAt.smul_const
  apply HasDerivAt.div_const
  simpa only [one_mul] using (((hasDerivAt_id' (1:ℝ)).mul_const (gap y)).const_sub topTime)

/-- Conormal by nondegenerate restriction. -/
theorem dΩ_pull (hy : y ∈ sector r.wall r.cap)
    (he : y 0 = -rad (sp y)) :
    ∃ s : ℝ, ∀ v, fderiv ℝ r.Ω0 (r.YZ y) (jacmat r.YZ y *ᵥ v) =
      s * bil (eta 4) y v := by
  have hn : y 0 < 0 := he.trans_lt (neg_lt_zero.mpr hy.1.1)
  have hu : Q y = 0 := by rw [Q_eq, he, neg_sq, sub_self, zero_div]
  have hd : fderiv ℝ Q y ≠ 0 := by
    intro e
    have h := pd_Q 0 y
    rw [pd, e, _root_.zero_apply, eta_mulVec_apply, ite_eq_left rfl] at h
    exact (neg_pos.mpr hn).ne h
  have buf := yBuffer hr hy
  have h : ∀ᶠ x in 𝓝 y, Q x = 0 → (r.Ω0 ∘ r.YZ) x = 0 := by
    filter_upwards [r.isOpen_buffer.mem_nhds buf,
      (continuous_apply 0).continuousAt.eventually (eventually_lt_nhds hn)] with x hx hx0 ee
    apply hr.zero _ ((hr.scri_YZ _ hx).mpr ?_)
    rw [Q_eq, div_eq_zero_iff, or_iff_left (by norm_num), sub_eq_zero,
      sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg (rad_nonneg _), abs_of_neg hx0] at ee
    rw [ee, neg_neg]
  have ht := (hr.cd_YZ y buf).differentiableAt (by decide)
  have hb := (hr.cap.sectionAt (hr.YZ_K hy)).diff_Ω
  have d := SmoothBranching.Division.fderiv_eq_smul_quot ((cd_Q y).of_le (by decide)) hu hd (hb.comp y ht) h
  refine ⟨SmoothBranching.Division.quot Q (r.Ω0 ∘ r.YZ) y, fun v => ?_⟩
  specialize d v
  rw [fderiv_comp _ hb ht, ContinuousLinearMap.comp_apply, fderiv_Q, smul_eq_mul, mul_comm] at d
  rw [jacmat_mulVec]
  exact d

theorem ruled {A : Conn} {I : V 4 → V 6} (s : CapFields r A I)
    (hy : y ∈ sector r.wall r.cap) (he : y 0 = -rad (sp y)) :
    ∃ t : ℝ, yMetric r A y *ᵥ y = t • (eta 4 *ᵥ y) := by
  have b := yBuffer hr hy
  have hs := (hr.scri_YZ y b).mpr he.symm
  have hn : r.YZ y ≠ 0 := fun ee => (yTime hr hy).ne' (congrFun ee 0)
  obtain ⟨q, e⟩ := dΩ_pull hr hy he
  obtain ⟨a, ha, h⟩ := hr.cap.radial hs hn
  change (r.g0 (r.YZ y))⁻¹ *ᵥ grad r.Ω0 (r.YZ y) = _ at h
  have hd : (r.g0 (r.YZ y)).det ≠ 0 := (hr.cap.reg (hr.YZ_K hy)).good.det
  have jac : jacmat r.YZ y *ᵥ y =
      (-gap y / late y * a⁻¹) • ((r.g0 (r.YZ y))⁻¹ *ᵥ grad r.Ω0 (r.YZ y)) := by
    rw [jac_radial hr hy, mul_smul, h, inv_smul_smul₀ ha]
  refine ⟨(-gap y / late y * a⁻¹) * q, funext fun i => ?_⟩
  rw [← bil_single_left, yMetric, s.metric_eq hs, bil_pull, jac, bil_smul_right,
    Face.raise hd, e, bil_comm (isSymm_eta _), bil_single_left, ← mul_assoc]
  rfl

end

/-! ## The exterior tests -/

/-- Exterior wedge with opening s. -/
def wedge (s : ℝ) : Set (V 4) := {x | |x 0| < s * rad (sp x)}

theorem open_wedge (s : ℝ) : IsOpen (wedge s) :=
  isOpen_lt (continuous_apply 0).abs
    (continuous_const.mul (continuous_rad.comp continuous_sp))

theorem smul_wedge {s d : ℝ} {x : V 4} (hd : 0 < d) (h : x ∈ wedge s) :
    d • x ∈ wedge s := by
  change |d * x 0| < _
  rw [abs_mul, sp_smul, rad_smul, abs_of_pos hd, mul_left_comm]
  exact mul_lt_mul_of_pos_left h hd

theorem wedge_mono {s t : ℝ} (hst : s ≤ t) : wedge s ⊆ wedge t := fun _ hx =>
  lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right hst (rad_nonneg _))

theorem wedge_space {s : ℝ} {x : V 4} (hs : s ≤ 1) (hx : x ∈ wedge s) :
    |x 0| < rad (sp x) := by
  rw [← one_mul (rad _)]
  exact wedge_mono hs hx

theorem wedge_zone {s : ℝ} (hs : s ≤ 1) : wedge s ⊆ zone s := by
  intro x hx
  have h := wedge_space hs hx
  exact ⟨(abs_nonneg _).trans_lt h, (abs_lt.mp h).1.le, (abs_lt.mp hx).2.le⟩

/-- Test point in a blown-up wedge. -/
structure Test (s : ℝ) (d : Hy ℝ) (x : Hy (V 4)) (x₀ : V 4) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺ 1
  near : Near (𝓝 x₀) x
  mem : x₀ ∈ wedge s
  le : s ≤ 1

variable {d : Hy ℝ} {x : Hy (V 4)} {x₀ : V 4} {s : ℝ}

namespace Test
section

variable (p : Test s d x x₀)
include p

theorem spacelike : |x₀ 0| < rad (sp x₀) := wedge_space p.le p.mem

theorem qne : Q x₀ ≠ 0 := (Q_pos.mpr p.spacelike).ne'

theorem ev : Ev (x ∈ wedge s) :=
  p.near.open (open_wedge _) p.mem

theorem ev_q : Ev (Q x ≠ 0) := p.ev.mono fun hx => (Q_pos.mpr (wedge_space p.le hx)).ne'

end

variable (p : Test r.wall d x x₀)
include p

theorem tail : TailPoint r d x x₀ :=
  ⟨p.pos, p.tiny, p.ev.mono (fun hx => wedge_zone p.le hx),
    wedge_zone p.le p.mem, p.near⟩

/-- Through a neighborhood the scaled point belongs to the sector
and maps into the interior of K. -/
theorem region (hr : r.Good) :
    Ev (∀ᶠ v in 𝓝 x, d • v ∈ sector r.wall r.cap ∧ r.YZ (d • v) ∈ interior r.K) := by
  have hz := p.tail.interior hr (abs_lt.mp p.spacelike).1 (abs_lt.mp p.mem).2
  have sm : Near (𝓝 (0 : V 4)) (d • x) := by
    simpa only [zero_smul] using (near_zero_iff.mpr p.tiny).smul p.near
  have he : Ev (gap (d • x) < r.cap) := by
    apply sm.open (isOpen_lt continuous_gap (continuous_const (y := r.cap)))
    simpa [gap] using hr.cap_pos
  filter_upwards [p.ev, p.pos, hz, he, p.tail.cd_ζ hr] with _ hx hd hi hg hc
  have cg : Continuous (fun v : V 4 => gap (d • v)) :=
    continuous_gap.comp (continuous_id'.const_smul (d : ℝ))
  filter_upwards [(open_wedge _).mem_nhds hx,
    hc.continuousAt (isOpen_interior.mem_nhds hi),
    cg.continuousAt.eventually (eventually_lt_nhds hg)] with v hv hi hg
  exact ⟨⟨wedge_zone p.le (smul_wedge hd hv), hg.le⟩, hi⟩

end Test

theorem wall_le (hr : r.Good) : r.wall ≤ 1 :=
  (hr.wall_small.trans (by norm_num)).le

/-! ## Metric estimates -/

def scaled (g : V 4 → Mat 4 4) (d : ℝ) : V 4 → Mat 4 4 :=
  fun v => g (d • v)

def scaledΩ (r : Rig) (I : V 4 → V 6) (d : ℝ) : V 4 → ℝ :=
  fun v => d⁻¹ ^ 2 * yScale r I (d • v)

/-- Interior input, common to estimates in families tending to the
quiet case and estimates in a single fixed solution. -/
abbrev Band (r : Rig) (A : Hy Conn) (I : Hy (V 4 → V 6)) (d : Hy ℝ) :=
  LateSection r A I d (d ^ (0.62 : ℝ))

theorem tiny (hpos : Ev (0 < d)) (hd : d ≺ 1) : d ^ (0.62 : ℝ) ≺ 1 := by
  aprice [hd, hpos]

theorem scaled_eq (r : Rig) (A : Conn) {d : ℝ} (hd : 0 < d) :
    scaled (yMetric r A) d = fun v => Cartan.metric (r.tailA A d v) := by
  funext v
  rw [Rig.tailA, metric_boostA hd.ne', metric_pullback]
  rfl

theorem scaledΩ_eq (r : Rig) (I : V 4 → V 6) (d : ℝ) :
    scaledΩ r I d = fun v => r.tailI I d v 0 := by
  funext v
  rw [Rig.tailI, boostI_top]
  rfl

section

variable {A : Hy Conn} {I : Hy (V 4 → V 6)}

theorem ref_bound (hr : r.Good) (p : TailPoint r d x x₀) :
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => r.tailA r.A0 d v - r.flat) x ∧
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => r.tailI r.I0 d v - r.flatI v) x := by
  have h := hr.estimates _ _ p.pos p.tiny (p.zonePlus hr) (p.order_gap hr)
  have hb : d ^ (0.8 : ℝ) ≲[Budget.base] d ^ (0.62 : ℝ) := by aprice [p.pos, p.tiny]
  exact ⟨h.1.mono hb, h.2.mono hb⟩

/-- Flatness through boundary or interior, according to order k. -/
theorem flat_k (hr : r.Good) (p : TailPoint r d x x₀) (k : ℕ)
    (h : JetAt .base k (d ^ (0.62 : ℝ)) (r.tailA A d - r.tailA r.A0 d) x) :
    JetAt .base k (d ^ (0.62 : ℝ)) (fun v => scaled (yMetric r A) d v - eta 4) x := by
  have diff : JetAt .base k (d ^ (0.62 : ℝ)) (fun v => r.tailA A d v - r.flat) x := by
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using h.add ((ref_bound hr p).1 k)
  have j0 : JetAt .base k 1 (fun _ => r.flat) x := .const (.const _)
  have we := tiny p.pos p.tiny
  have j : JetAt .base k 1 (r.tailA A d) x := by
    simpa only [sub_add_cancel] using (diff.mono (Budget.bound_base.mpr we.bound)).add j0
  have n : Near (𝓝 r.flat) (r.tailA A d x) :=
    near_pert we (.const _) (Budget.bound_base.mp diff.val)
  refine (diff.comp_sub_of_near j j0 (show ContDiffAt _ _ Cartan.metric _ from cd_metric contDiffAt_id)
    n (.const _)).congr ?_
  filter_upwards [p.pos] with _ hd
  exact .of_forall fun v => by rw [scaled_eq _ _ hd, hr.flat_metric]

theorem flat1 {A : Conn} (hr : r.Good) (h : Lasts r A) (p : TailPoint r d x x₀) :
    JetAt .base 1 (d ^ (0.62 : ℝ)) (fun v => yMetric r A (d • v) - eta 4) x :=
  flat_k hr p 1 (h _ _ _ p).1

theorem close_g (h : Band r A I d) (p : Test r.wall d x x₀) :
    CloseJet (d ^ (0.62 : ℝ)) (scaled (yMetric r A) d) (fun _ => eta 4) x (eta 4) :=
  ⟨h.tiny, .of_std p.near contDiffAt_const, fun k =>
    flat_k h.toGood p.tail k ((h.lateA p.tail).2 (abs_lt.mp p.spacelike).1 (abs_lt.mp p.mem).2 k)⟩

theorem close_Ω (h : Band r A I d) (p : Test r.wall d x x₀) :
    CloseJet (d ^ (0.62 : ℝ)) (scaledΩ r I d) Q x (Q x₀) := by
  refine ⟨h.tiny, .of_std p.near (cd_Q _), ?_⟩
  have j := h.close_tailI p.tail (abs_lt.mp p.spacelike).1 (abs_lt.mp p.mem).2
  refine ((j.diff.add (ref_bound h.toGood p.tail).2).apply 0).congr
    (.of_forall (.of_forall fun v => ?_))
  beta_reduce
  rw [Pi.sub_apply, scaledΩ_eq, Pi.sub_apply, sub_add_sub_cancel]
  rfl

theorem uniform_band {ε : Hy ℝ}
    (h : Perturb r A ε I) (hpos : Ev (0 < d)) (hd : d ≺ 1) :
    Band r A I d := by
  have l := h.lateSection hd
  refine ⟨⟨l.toGood, tiny hpos hd, ?_⟩, l.par, l.trace⟩
  intro y y₀ p
  have hb : ε * d ^ (0.62 : ℝ) ≲ d ^ (0.62 : ℝ) := by aprice [h.tiny]
  exact ⟨(l.lateA p).1.trans hb, fun hm hp => ((l.lateA p).2 hm hp).mono (Budget.bound_base.mpr hb)⟩

end

section

variable {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
include sol

theorem geom {y} (hy : y ∈ sector r.wall r.cap) : Coord.IsMetricAt ∞ (yMetric r A) y :=
  sol.yMet (yBuffer sol.rig hy) (sol.rig.YZ_K hy)

theorem band (hpos : Ev (0 < d)) (hd : d ≺ 1) : Band r A I d := by
  refine ⟨⟨sol.rig, tiny hpos hd, ?_⟩,
    .of_forall fun _ hz => sol.sectionAt hz, .of_forall fun h => sol.trace h⟩
  intro y y₀ p
  obtain ⟨j, j'⟩ := sol.lasts _ _ _ p
  exact ⟨Budget.bound_base.mp j.val, j'⟩

end

/-! ## Exterior physical curvature

On the interior we use the physical Riemann tensor in both directions:
the rough only-bounded jet estimates from the metric give us a priori
bounds interior for divided curvature; improved estimates for the latter,
after propagation, feed right back.
-/

def yPhysical (r : Rig) (A : Conn) (I : V 4 → V 6) :=
  phys (yMetric r A) (yScale r I)

theorem yPhysical_eq (r : Rig) (A : Conn) (I : V 4 → V 6) :
    yPhysical r A I = Coord.pullback r.YZ (phys (toMetric A) (omegaOf I)) := by
  funext y
  rw [Coord.pullback, phys, smul_pull]
  rfl

theorem vac_riemann {g : V 4 → Mat 4 4} {y}
    (hric : Coord.ricci g y = 0) :
    Coord.riemann g y = Coord.weyl g y := by
  have : Coord.scalar g y = 0 := by simp [Coord.scalar, hric]
  rw [Coord.weyl, Coord.schouten, hric, this, zero_div, zero_smul, sub_zero,
    smul_zero, kulkarni_zero, sub_zero]

section

variable {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
include sol

theorem physical {z} (hz : z ∈ interior r.K) :
    Coord.IsMetricAt ∞ (phys (toMetric A) (omegaOf I)) z := by
  have h : Coord.IsMetricAt ∞ (toMetric A) z := (sol.reg (interior_subset hz)).isMetricAt
  have w := cd_omegaOf (sol.cdI (interior_subset hz))
  refine ⟨((w.inv (sol.ne hz)).pow _).smul h.contDiffAt,
    h.eventually_isSymm.mono fun _ hy => hy.smul _, ?_⟩
  rw [phys, det_smul]
  exact mul_ne_zero (pow_ne_zero _ <| pow_ne_zero _ <| inv_ne_zero (sol.ne hz)) h.det_ne

theorem yphysical {y} (hy : y ∈ sector r.wall r.cap) (hint : r.YZ y ∈ interior r.K) :
    Coord.IsMetricAt ∞ (yPhysical r A I) y := by
  rw [yPhysical_eq]
  have b := yBuffer sol.rig hy
  exact (physical sol hint).pullback (sol.rig.cd_YZ _ b) (sol.rig.det_YZ _ b)

variable [GeometryAPI]

theorem riemann [CurvatureAPI] [ConformalAPI] {D} (hd : Division r A I D)
    {y} (hy : y ∈ sector r.wall r.cap) (hi : r.YZ y ∈ interior r.K) :
    Coord.riemann (yPhysical r A I) y = (yScale r I y)⁻¹ • D y := by
  have b := yBuffer sol.rig hy
  have cd := sol.rig.cd_YZ _ b
  have vac : Coord.ricci (yPhysical r A I) y = 0 := by
    rw [yPhysical_eq, ((physical sol hi).of_le _).ricci_pullback (cd.of_le (by decide))
      (sol.rig.det_YZ _ b), Coord.pullback, sol.ricci hi, zero_pull]
    decide
  have h : ContDiffAt ℝ ∞ (yScale r I) y :=
    (cd_omegaOf (sol.cdI (interior_subset hi))).comp y cd
  have hn : yScale r I y ≠ 0 := sol.ne hi
  rw [vac_riemann vac, ((yphysical sol hy hi).of_le _).conformal_weyl
    ((geom sol hy).of_le (by decide)) ((h.inv hn).of_le (by decide)) (inv_ne_zero hn)
    (.of_forall fun _ => rfl), hd.divides y hy]
  · rw [Pi.inv_apply, sq, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
  · decide

end

def zoomPhys (r : Rig) (A : Conn) (I : V 4 → V 6) (d : ℝ) :=
  phys (scaled (yMetric r A) d) (scaledΩ r I d)

theorem zoomPhys_eq (r : Rig) (A : Conn) (I : V 4 → V 6) (d : ℝ) (v : V 4) :
    zoomPhys r A I d v = d ^ 4 • yPhysical r A I (d • v) := by
  rw [zoomPhys, phys, scaled, scaledΩ, mul_inv, ← inv_pow, inv_inv, mul_pow,
    ← pow_mul, yPhysical, phys, smul_smul]

theorem jac_scale (d : ℝ) (v : V 4) :
    jacmat (fun x => d • id x) v = d • (1 : Mat 4 4) := by
  rw [← jacmat_id (z := v)]
  ext i j
  rw [Matrix.smul_apply, jacmat_apply, jacmat_apply, pd_fun_const_smul]
  rfl

theorem zoomPhys_pb (r : Rig) (A : Conn) (I : V 4 → V 6) (d : ℝ) :
    zoomPhys r A I d = d ^ 2 • Coord.pullback (fun x => d • id x) (yPhysical r A I) := by
  funext v
  rw [zoomPhys_eq, Pi.smul_apply, Coord.pullback, jac_scale, pull_smul, pull_one, smul_smul, ← pow_add]
  rfl

theorem pull4_smul (T : T4 4) (a : ℝ) (B : Mat 4 4) :
    pull4 T (a • B) = a ^ 4 • pull4 T B := by
  ext
  simp only [pull4, eval4, Matrix.col_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  tensor_ring

theorem zoom_D [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
    {D} (h : Division r A I D) {d : ℝ} (hd : 0 < d) {v : V 4}
    (hy : d • v ∈ sector r.wall r.cap) (hi : r.YZ (d • v) ∈ interior r.K) :
    d ^ 4 • D (d • v) = scaledΩ r I d v • Coord.riemann (zoomPhys r A I d) v := by
  let f (x : V 4) := d • id x
  have hc : ContDiffAt ℝ 3 f v := contDiffAt_id.const_smul d
  have hn : (jacmat f v).det ≠ 0 := by
    rw [jac_scale, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hd.ne'
  have g : Coord.IsMetricAt 2 (yPhysical r A I) (f v) :=
    (yphysical sol hy hi).of_le (by decide)
  have ne : yScale r I (d • v) ≠ 0 := sol.ne hi
  rw [zoomPhys_pb, Coord.riemann_smul (pow_ne_zero _ hd.ne'), Pi.smul_apply,
    g.riemann_pullback hc hn, jac_scale, pull4_smul, pull4_one,
    show f v = d • v by rfl, riemann sol h hy hi, scaledΩ, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

def conform (z : Mat 4 4 × ℝ) := z.2⁻¹ ^ 2 • z.1
def model (x : V 4) := (Q x)⁻¹ ^ 2 • eta 4

theorem close_zoom {A : Hy Conn} {I : Hy (V 4 → V 6)}
    (h : Band r A I d) (p : Test r.wall d x x₀) :
    CloseJet (d ^ (0.62 : ℝ)) (zoomPhys r A I d) model x (model x₀) := by
  have cd : ContDiffAt ℝ ∞ conform (eta 4, Q x₀) :=
    ((contDiffAt_snd.inv p.qne).pow _).smul contDiffAt_fst
  exact ((close_g h p).prodMk (close_Ω h p)).map cd

/-! ## Interior jet bounds for divided Weyl -/

def christSlot (z : Mat 4 4 × (V 4 →L[ℝ] Mat 4 4)) : T3 4 :=
  fun i j k => 2⁻¹ * ∑ l, z.1⁻¹ i l *
    (z.2 (Pi.single j 1) k l + z.2 (Pi.single k 1) j l - z.2 (Pi.single l 1) j k)

def rSlot (z : Mat 4 4 × T3 4 × (V 4 →L[ℝ] T3 4)) : T4 4 :=
  let g := z.1
  let c := z.2.1
  let dc := fun i => z.2.2 (Pi.single i 1)
  fun i j k l => ∑ a, g i a *
    (dc k a l j - dc l a k j + ∑ b, (c a k b * c b l j - c a l b * c b k j))

theorem cd_christ {z} (hd : z.1.det ≠ 0) : ContDiffAt ℝ ∞ christSlot z := by
  unfold christSlot
  smooth_at
  exact hd

theorem cd_rSlot (z) : ContDiffAt ℝ ∞ rSlot z := by
  unfold rSlot
  smooth_at

theorem tame_riemann {g g₀ : Hy (V 4 → Mat 4 4)}
    {ε : Hy ℝ} {a : Mat 4 4} (j : CloseJet ε g g₀ x a) (h : a.det ≠ 0) :
    AllJetAt .base 1 (Coord.riemann g) x := by
  obtain ⟨_, jd⟩ := j.with_fderiv
  have jc := (j.prodMk jd).map (cd_christ h)
  change CloseJet ε (Coord.christ g) (Coord.christ g₀) _ _ at jc
  obtain ⟨_, jc'⟩ := jc.with_fderiv
  exact ((j.prodMk (jc.prodMk jc')).map (cd_rSlot _)).shadow.jet

theorem tame [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
    {D} (hd : Division r A I D) (p : Test r.wall d x x₀) :
    AllJetAt .base 1 (fun v => d ^ 4 • D (d • v)) x := by
  have h := band sol p.pos p.tiny
  have hn : (model x₀).det ≠ 0 := by
    rw [model, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero p.qne))) (lorentz_eta _).det_ne
  have jr := tame_riemann (close_zoom h p) hn
  have j : AllJetAt .base 1 (fun v => scaledΩ r I d v • Coord.riemann (zoomPhys r A I d) v) x := by
    simpa only [mul_one] using (close_Ω h p).shadow.jet.smul jr
  refine j.congr ?_
  filter_upwards [p.pos, p.region sol.rig] with _ hp h
  exact h.mono fun _ hv => zoom_D sol hd hp hv.1 hv.2

/-! ## Inversion of a fixed exterior wedge -/

/-- If boost is small, inversion sends a narrower wedge to a wider one. -/
theorem boost_wedge (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ B : Mat 4 4 in 𝓝 1, MapsTo (invert B) (wedge (s / 2)) (wedge s) := by
  let K := {x : V 4 | ‖x‖ ≤ 1 ∧ rad (sp x) = 1 ∧ |x 0| ≤ s / 2}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : V 4) 1).of_isClosed_subset
    · exact (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_eq (continuous_rad.comp continuous_sp) continuous_const).inter
          (isClosed_le (continuous_apply 0).abs continuous_const))
    · intro x hx
      exact Metric.mem_closedBall.mpr (by simpa using hx.1)
  let n := {p : Mat 4 4 × V 4 | p.1 *ᵥ p.2 ∈ wedge s}
  have ho : IsOpen n := (open_wedge s).preimage (continuous_fst.matrix_mulVec continuous_snd)
  have hv : {1} ×ˢ K ⊆ n := by
    rintro ⟨B, v⟩ ⟨(rfl : B = 1), -, he, h⟩
    change (1 : Mat 4 4) *ᵥ v ∈ wedge s
    rw [one_mulVec]
    change |v 0| < _
    exact h.trans_lt (by rw [he, mul_one]; exact half_lt_self hs.1)
  obtain ⟨_, _, hu, _, hsu, hKv, hmap⟩ := generalized_tube_lemma isCompact_singleton hK ho hv
  filter_upwards [hu.mem_nhds (hsu rfl)] with B hB
  intro x hx
  have le := (half_lt_self hs.1).le.trans hs.2.le
  let t := rad (sp x)
  have ht : 0 < t := (wedge_zone le hx).1
  let v := t⁻¹ • x
  have hm : v ∈ K := by
    have he : rad (sp v) = 1 := by
      rw [sp_smul, rad_smul, abs_of_pos (inv_pos.mpr ht)]
      exact inv_mul_cancel₀ ht.ne'
    have vw := smul_wedge (inv_pos.mpr ht) hx
    refine ⟨(norm_le_of_mem_zone le (wedge_zone le vw)).trans he.le, he, ?_⟩
    have h : |v 0| < s / 2 * rad (sp v) := vw
    simpa only [he, mul_one] using h.le
  have b : B *ᵥ v ∈ wedge s := hmap (show (B, v) ∈ _ from ⟨hB, hKv hm⟩)
  have b' := smul_wedge ht b
  rw [mulVec_smul, smul_inv_smul₀ ht.ne'] at b'
  exact smul_wedge (inv_pos.mpr (Q_pos.mpr (wedge_space le hx))) b'

/-- Test at which the inverted shadow is a good chamber test. -/
structure Span (r : Rig) (B : Mat 4 4) (s : ℝ)
    (d : Hy ℝ) (x : Hy (V 4)) (x₀ : V 4) : Prop extends Test s d x x₀ where
  lor : pull (eta 4) B = eta 4
  rig : r.Good
  img : invert B x₀ ∈ wedge r.wall

variable {B : Mat 4 4}

namespace Span

variable (p : Span r B s d x x₀)
include p

theorem cd : ContDiffAt ℝ ∞ (invert B) x₀ :=
  cd_invert B p.qne

theorem jet : AllJetAt .base 1 (invert B) x :=
  .of_near p.cd p.near

theorem jac : JetShadow (jacmat (invert B)) x (jacmat (invert B) x₀) :=
  .of_std p.near (p.cd.jacmat le_rfl)

theorem send : Test r.wall d (invert B x) (invert B x₀) :=
  ⟨p.pos, p.toTest.tiny, p.near.map_nhds p.cd.continuousAt, p.img, wall_le p.rig⟩

end Span

/-- Single good point through the transitions. -/
structure Across (r : Rig) (B : Mat 4 4) (d : ℝ) (v : V 4) : Prop where
  pos : 0 < d
  qne : Q v ≠ 0
  lor : pull (eta 4) B = eta 4
  rig : r.Good
  sector : d • invert B v ∈ sector r.wall r.cap
  inside : r.YZ (d • invert B v) ∈ interior r.K

theorem Span.across (p : Span r B s d x x₀) :
    Ev (∀ᶠ v in 𝓝 x, Across r B d v) := by
  filter_upwards [p.pos, p.ev_q, p.send.region p.rig] with _ hd hn h
  filter_upwards [(cd_Q x).continuousAt.eventually_ne hn,
    (cd_invert B hn).continuousAt.eventually h] with v hv h
  exact ⟨hd, hv, p.lor, p.rig, h.1, h.2⟩

namespace Across

variable {A : Conn} {I : V 4 → V 6} {d : ℝ} {v : V 4}
  (p : Across r B d v)
include p

theorem qx : Q (d⁻¹ • v) ≠ 0 := by
  rw [Q_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero p.pos.ne')) p.qne

omit p in
theorem image : invert B (d⁻¹ • v) = d • invert B v := by
  rw [invert_smul, inv_inv]

theorem jac :
    jacmat (invert B) (d⁻¹ • v) = d ^ 2 • jacmat (invert B) v := by
  rw [jacmat_invert_smul _ (inv_ne_zero p.pos.ne') p.qne, inv_inv]

theorem eq_pb : metric r B A I =ᶠ[𝓝 (d⁻¹ • v)]
    Coord.pullback (invert B) (yPhysical r A I) := by
  rw [yPhysical_eq]
  have m : invert B (d⁻¹ • v) ∈ r.buffer :=
    image.symm ▸ yBuffer p.rig p.sector
  filter_upwards [(cd_invert B p.qx).continuousAt (r.isOpen_buffer.mem_nhds m),
    (cd_Q _).continuousAt.eventually_ne p.qx] with w hw hn
  exact Coord.pullback_comp ((p.rig.cd_YZ _ hw).differentiableAt (by decide))
    ((cd_invert B hn).differentiableAt (by decide)) _

theorem metric_eq : metric r B A I (d⁻¹ • v) =
    pull (zoomPhys r A I d (invert B v)) (jacmat (invert B) v) := by
  rw [p.eq_pb.eq_of_nhds, Coord.pullback, image, p.jac, pull_smul, ← pow_mul,
    zoomPhys_eq, smul_pull]

theorem flat_eq : pull (model (invert B v)) (jacmat (invert B) v) = eta 4 := by
  rw [model, Q_invert p.lor, inv_inv, smul_pull, pull_invert p.lor p.qne, smul_smul,
    ← mul_pow, mul_inv_cancel₀ p.qne, one_pow, one_smul]

variable (sol : CapFields r A I)
include sol

theorem reg_inner : Coord.IsMetricAt ∞ (yPhysical r A I) (invert B (d⁻¹ • v)) := by
  rw [image]
  exact yphysical sol p.sector p.inside

theorem reg : Coord.IsMetricAt ∞ (metric r B A I) (d⁻¹ • v) :=
  ((p.reg_inner sol).pullback (cd_invert B p.qx) (det_jacmat_invert p.lor p.qx)).congr p.eq_pb

/-- Scaled curvature identity. -/
theorem curvature [CurvatureAPI] [GeometryAPI] [ConformalAPI] {D} (hd : Division r A I D) :
    d⁻¹ ^ 2 • Coord.riemann (metric r B A I) (d⁻¹ • v) =
      pull4 ((scaledΩ r I d (invert B v))⁻¹ • d ^ 4 • D (d • invert B v)) (jacmat (invert B) v) := by
  rw [Coord.riemann_congr p.eq_pb, ((p.reg_inner sol).of_le (by decide)).riemann_pullback
    ((cd_invert B p.qx).of_le (by decide)) (det_jacmat_invert p.lor p.qx),
    image, riemann sol hd p.sector p.inside, p.jac, pull4_smul, scaledΩ, Cotton.smul_pull4,
    Cotton.smul_pull4, Cotton.smul_pull4, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_inv, ← inv_pow, inv_inv]
  have := p.pos.ne'
  field_simp

end Across

theorem Span.estimate {A : Hy Conn} {I : Hy (V 4 → V 6)}
    (p : Span r B s d x x₀) (h : Band r A I d) :
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => metric r B A I (d⁻¹ • v) - eta 4) x := by
  have j := (close_zoom h p.send).precomp p.jet
  have j₂ := CloseJet.refl h.tiny p.jac
  refine ((j.prodMk j₂).map
    (show ContDiffAt _ _ (fun z => pull z.1 z.2) _ from contDiffAt_fst.pull contDiffAt_snd)).diff.congr ?_
  filter_upwards [p.across] with _ h
  filter_upwards [h] with v hv
  rw [hv.metric_eq, Pi.sub_apply, Function.comp_apply, Function.comp_apply, hv.flat_eq]

/-! ## The gain

Normalize divided curvature now by d³ instead of d⁴, so leading
model order one. Combine estimates with remainder d^0.605.
-/

theorem close_D (p : Test r.wall d x x₀) {D L : V 4 → T4 4}
    (hc : ContDiffAt ℝ ∞ L x₀)
    (h : AllJetAt .base (d ^ (1.605 : ℝ)) (fun v => d ^ 4 • D (d • v) - d • L v) x) :
    CloseJet (d ^ (0.605 : ℝ)) (fun v => d ^ 3 • D (d • v)) L x (L x₀) := by
  refine ⟨by aprice [p.pos, p.tiny], .of_std p.near hc, ?_⟩
  refine ((h.const_smul (c := d⁻¹) .rfl).mono (by aprice [p.pos])).congr ?_
  filter_upwards [p.pos] with _ hd using .of_forall fun v => by
    beta_reduce
    rw [smul_sub, inv_smul_smul₀ hd.ne', pow_succ' _ 3, mul_smul, inv_smul_smul₀ hd.ne']
    rfl

def render (z : (T4 4 × ℝ) × Mat 4 4) :=
  pull4 (z.1.2⁻¹ • z.1.1) z.2

theorem cd_pull (z : T4 4 × Mat 4 4) :
    ContDiffAt ℝ ∞ (fun p => pull4 p.1 p.2) z := by
  unfold pull4 eval4
  simp only [Matrix.col_apply]
  smooth_at

theorem cd_render {z} (h : z.1.2 ≠ 0) : ContDiffAt ℝ ∞ render z := by
  apply (cd_pull _).comp z (f := fun z : (T4 4 × ℝ) × Mat 4 4 => (z.1.2⁻¹ • z.1.1, z.2))
  smooth_at
  exact h

theorem Across.render_eq [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
    {D} (hd : Division r A I D)
    {d : ℝ} {v} (p : Across r B d v) {H} {L : V 4 → T4 4}
    (hl : linR H v = Q v • pull4 (L (invert B v)) (jacmat (invert B) v)) :
    d⁻¹ ^ 2 • Coord.riemann (metric r B A I) (d⁻¹ • v) - d • linR H v =
      d • (render ((d ^ 3 • D (d • invert B v), scaledΩ r I d (invert B v)), jacmat (invert B) v) -
        render ((L (invert B v), Q (invert B v)), jacmat (invert B) v)) := by
  simp only [render, p.curvature sol hd, hl, Q_invert p.lor, inv_inv, Cotton.smul_pull4]
  rw [smul_sub, smul_comm d (scaledΩ r I d (invert B v))⁻¹,
    pow_succ' d 3, mul_smul]

theorem Span.error [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
    {D} (hd : Division r A I D)
    {b : Blueprint} {o c} (hb : b.Valid o c) (p : Span r b.B s d x x₀)
    (gain : AllJetAt .base (d ^ (1.605 : ℝ)) (fun v => d ^ 4 • D (d • v) - d • b.D v)
      (invert b.B x)) :
    AllJetAt .base (d ^ (1.605 : ℝ))
      (fun v => d⁻¹ ^ 2 • Coord.riemann (metric r b.B A I) (d⁻¹ • v) - d • linR b.H v) x := by
  have q := p.send
  have m := zone_mono q.le (wedge_zone q.le q.mem)
  have j := close_D q (hb.leading.maxwell _ m).cd gain
  have w := close_Ω (band sol p.pos p.toTest.tiny) q
  have w' : CloseJet (d ^ (0.605 : ℝ)) (scaledΩ r I d) Q (invert b.B x) (Q (invert b.B x₀)) :=
    ⟨j.tiny, w.refJet, w.diff.mono (by aprice [p.pos, p.toTest.tiny])⟩
  have k := ((j.prodMk w').precomp p.jet).prodMk (CloseJet.refl j.tiny p.jac)
  have diff := (k.map (cd_render q.qne)).diff
  refine ((diff.const_smul (c := d) .rfl).mono (by aprice [p.pos])).congr ?_
  filter_upwards [p.across, p.ev] with _ hi hx
  filter_upwards [hi, (open_wedge _).mem_nhds hx] with v hv h
  exact hv.render_eq sol hd (hb.curvature v (wedge_space p.le h))

/-! ## Propagation and conclusion -/

theorem input [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    {A : Conn} {I : V 4 → V 6} (sol : CapFields r A I)
    {D} (hd : Division r A I D) :
    EM.Input r.wall r.cap (yMetric r A) D where
  wall := ⟨sol.rig.wall_pos, sol.rig.wall_lt.trans sol.rig.a_lt⟩
  pos := sol.rig.cap_pos
  metric _ := geom sol
  maxwell := hd.maxwell
  ruled _ := ruled sol.rig sol
  flat _ _ _ hp ht hz hn hm := flat1 sol.rig sol.lasts ⟨hp, ht, hm, hz, hn⟩
  tame _ _ _ hp ht hz hn := tame sol hd ⟨hp, ht, hn, hz, wall_le sol.rig⟩

public theorem provider [CurvatureAPI] [GeometryAPI] [ConformalAPI]
    [CottonAPI] [FieldAPI] : PipeAPI where
  rough {r k o} lat := by
    have hr := lat.rig
    have hw : r.wall ∈ Ioo (0:ℝ) 1 := ⟨hr.wall_pos, hr.wall_small.trans (by norm_num)⟩
    filter_upwards [boost_wedge hw] with B he
    rintro b A I f c rfl tint hs hb
    obtain ⟨D, hd, hD⟩ := CottonAPI.etched lat tint hs
    have sol := hs.toCapFields
    have gain := FieldAPI.gain lat.rose (input sol hd) hD hb.leading
    have s : r.wall / 2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hw.1, (half_lt_self hw.1).trans hw.2⟩
    refine ⟨_, s, ?_⟩
    intro d x x₀ hp ht hn hm
    have p : Span r b.B (r.wall / 2) d x x₀ :=
      ⟨⟨hp, ht, hn, hm, s.2.le⟩, hb.lorentz, hr, he hm⟩
    refine ⟨?_, p.estimate (band sol hp ht),
      p.error sol hd hb (gain _ _ _ hp ht p.send.mem p.send.near)⟩
    exact p.across.mono fun h => h.self_of_nhds.reg sol
  uniform {r _ _ _} h {d x x₀} hp ht hn hm := by
    have p : Test r.wall d x x₀ := ⟨hp, ht, hn, hm, wall_le h.toGood⟩
    have q : Span r 1 r.wall d x x₀ := by
      refine ⟨p, pull_one _, h.toGood, ?_⟩
      rw [invert_one]
      exact smul_wedge (inv_pos.mpr (Q_pos.mpr p.spacelike)) hm
    exact q.estimate (uniform_band h hp ht)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Pipe.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.Pipe
