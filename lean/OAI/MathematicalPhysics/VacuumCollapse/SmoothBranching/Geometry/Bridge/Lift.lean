module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.AjSlide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.RateGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Bridge.Match
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Passing to radial graphs

First, the sheet flows themselves satisfy the matching jets setup
of `Match`, so we obtain the exponent formula and flow identity.
Second, at tangency, build the needed Aj ribbon from variation in
the center direction. With north–south sheet dynamics we then
obtain all hypotheses of the station setup `Scene.Local`. We also
derive clamping in both regimes (tangent or strict).

This supplies `Sheet.BridgeAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Bridge

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter Function _root_.Set Graph Bichar RadGraph
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => ℝ × V 3

variable {h : Sheet} {g : Met} {P s t : ℝ} {e : Phase}

private lemma photon (l : Lives g s e t) : Photon g s e t where
  regular := l.finish.1
  momentum_ne := l.finish.2
  d_ray := l.deriv.differentiableAt
  wav := wav_spec l.finish.1.sliced l.finish.2
  raise_eq := by
    rw [show deriv (loc g s e) t = _ from l.base_deriv.deriv]
    exact raise_wav l.finish.1.sliced l.finish.2
  momentum := by
    rw [show freq g (loc g s e t) (mom g s e t) = _ from
      (funext (pushCov_apply l.finish.1 l.finish.2)).symm]
    exact l.deriv_cov

variable (v : h.Front g)

section Fits
include v

private lemma facing (s x) : fac (h.phase s x) = h.facing s x := by
  rw [fac, v.toValid.angle_phase]
  rfl

private lemma fits (s x) : Fits h.extGraph s (h.phase s x) where
  off := v.toValid.phase_ne s x
  pos := by rw [facing v]; exact v.face ..
  cd := (v.reg.cd_ext (by decide)).contDiffAt
  zero := by rw [Sheet.ext_gap]; exact v.toValid.gap_pt ..
  spatial u := by
    have e := v.conormal s x (tx 0 u)
    rw [Sheet.cov, cov_vertical] at e
    rw [Sheet.ext_gap, facing v, e, inv_mul_cancel_left₀ (v.face s x).ne']
    rfl

private lemma along (s x t) :
    Along g h.extGraph (loc g s (h.phase s x)) (mom g s (h.phase s x))
      (height g s (h.phase s x)) t := by
  refine Eventually.of_forall fun u => (photon (v.lives s x u)).hit ?_
  rw [v.invariant]
  exact fits v _ _

private lemma height_self (s x) :
    height g s (h.phase s x) s = - h.facing s x := by
  simp [height, facing v]

private lemma height_time (s x t) :
    h.m g s x t * height g s (h.phase s x) t = - h.facing t (h.step g s x t) := by
  have l := photon (v.lives s x t)
  rw [Sheet.m, l.height_eq, v.invariant, facing v, mult, Sheet.phase_snd,
    v.unit, one_div, mul_neg, inv_mul_cancel_left₀ l.norm_pos.ne']

lemma step_self (s x) : h.step g s x s = angle x := by
  simp [Sheet.step, v.toValid.angle_phase]

end Fits

private lemma base_loc (h : Sheet) (g : Met) (s x t) :
    base (loc g s (h.phase s x) t) = (t, h.step g s x t) := by
  rw [base, loc, tx_zero, sp_tx]
  rfl

/-! ## Linearization and regularity -/

variable {q : X} {k : ℕ∞ω}

lemma B_eq (hq : rad q.2 = 1) : h.B g q = angular g (h.extGraph.jet q) :=
  HJ.Ambient.B_eq hq

section Period
variable (per : h.Periodic g P)
include per

lemma period_metric : Periodic g (tx P 0) := congrFun per.metric

lemma period_speed (q y) : speed g (q + (P, 0), y) = speed g (q, y) := by
  have e := speed_shift (period_metric per) (q, y)
  change speed g (q + (P, 0), y + 0) = _ at e
  rwa [add_zero] at e

lemma period_exponent : Periodic (h.exponent g) (P, 0) := by
  intro q
  rw [Sheet.exponent, jet_shift per.ext_period, alpha_shift (period_metric per)]
  rfl

lemma period_B (t x) : h.B g (t + P, x) = h.B g (t, x) := by
  apply HJ.Ambient.B_period
  intro s y _
  rw [show (s + P, y) = (s, y) + (P, 0) by rw [Prod.mk_add_mk, add_zero],
    jet_shift per.ext_period, angular_shift (period_metric per)]

end Period

lemma qne (hq : rad q.2 = 1) : q.2 ≠ 0 := rad_pos_iff.mp (hq.symm ▸ zero_lt_one)

section
include v

lemma pos (hq : rad q.2 = 1) : 0 < h.extGraph.r q :=
  v.toValid.ext_reg.pos (mem_univ _) hq

lemma regular (hq : rad q.2 = 1) : Regular g (place q (h.extGraph.r q)) := by
  rw [place_pt _ hq]
  exact v.toValid.ext_regular hq

end

structure Up (h : Sheet) (g : Met) (k : ℕ∞ω) : Prop extends h.Front g where
  lo : 1 ≤ k
  hi : k + 1 ≤ ∞
  cd_ext : ContDiff ℝ (k + 1) h.extGraph.r
  cd_g {q : X} : rad q.2 = 1 → ContDiffAt ℝ (k + 1) g (place q (h.extGraph.r q))

lemma up_one (v : h.Front g) : Up h g 1 :=
  ⟨v, le_rfl, by decide, v.reg.cd_ext (by decide), fun hq => (regular v hq).cd⟩

lemma up (v : h.Front g) (lo : 1 ≤ k) (hi : k + 1 ≤ ∞)
    (hr : h.Reg (k + 1)) (hg : ∀ s x, ContDiffAt ℝ (k + 1) g (h.pt s x)) :
    Up h g k := by
  refine ⟨v, lo, hi, hr.cd_ext hi, fun {q} hq => ?_⟩
  rw [place_pt _ hq, Sheet.ext_pt hq]
  exact hg ..

namespace Up
variable (u : Up h g k)
include u

lemma top : k ≤ ∞ := le_self_add.trans u.hi

lemma jet (q : X) : ContDiffAt ℝ k h.extGraph.jet q :=
  jet_cd u.cd_ext.contDiffAt le_rfl

variable [SpeedAPI]

lemma cd_speed (hq : rad q.2 = 1) : ContDiffAt ℝ (k + 1) (speed g) (h.extGraph.jet q) :=
  speed_cd u.hi (qne hq) (pos u.toFront hq) (u.cd_g hq) (regular u.toFront hq).sliced _

lemma exponent (hq : rad q.2 = 1) : ContDiffAt ℝ k (h.exponent g) q :=
  (alpha_cd u.hi le_rfl (qne hq) (pos u.toFront hq) (u.cd_g hq)
    (regular u.toFront hq).sliced _).comp q (u.jet q)

lemma cd_B : ContDiff ℝ k (h.B g) := by
  have cd (q : X) (hq : rad q.2 = 1) : ContDiffAt ℝ k (angular g ∘ h.extGraph.jet) q :=
    (angular_cd u.top (qne hq) (pos u.toFront hq) ((u.cd_g hq).of_le le_self_add)
      (regular u.toFront hq).sliced _).comp q (u.jet q)
  exact HJ.Ambient.contDiff_B u.top (fun t x => cd (t, x))

lemma good : SphereField.Good (h.B g) k univ where
  cd _ _ := u.cd_B.contDiffAt
  tangent {t x} _ hx := by
    rw [B_eq (q := (t, x)) hx]
    have e : angle x ⬝ᵥ _ = 0 := angular_tangent g (h.extGraph.jet (t, x))
    rwa [angle_eq hx] at e
  one_le := u.lo
  le_infty := u.top
  interval := isPreconnected_univ
  zero_mem := mem_univ _

end Up

section Flow
variable [SpeedAPI]
include v

lemma null (q : X) (hq : rad q.2 = 1) : speed g (h.extGraph.jet q) = 0 := by
  obtain ⟨s, x⟩ := q
  have a := (along v s x s).null_speed
  rwa [res, comp_apply, comp_apply, base_loc, step_self v, angle_eq hq] at a

lemma outflow : h.extGraph.Outflow g univ :=
  (outflow_iff (v.toValid.ext_reg.of_le (by decide))
    (fun _ _ hx => (v.toValid.ext_regular hx).sliced)).mpr fun q _ hx => (null v q hx).le

lemma cd_speed (hq : rad q.2 = 1) : ContDiffAt ℝ 2 (speed g) (h.extGraph.jet q) :=
  (up_one v).cd_speed hq

lemma lin (q : X) (hq : rad q.2 = 1) (r : ℝ) (j : X →L[ℝ] ℝ) :
    fderiv ℝ (speed g) (h.extGraph.jet q) (0, r, j) =
      j (1, h.B g q) - h.exponent g q * r := by
  rw [B_eq hq]
  exact fderiv_speed (pos v hq) (regular v hq).sliced
    ((cd_speed v hq).differentiableAt (by decide)) _ _

lemma linearization (per : h.Periodic g P) (hr : h.Reg 3) :
    Aj.Linearization P (speed g) h.extGraph.r (h.B g) (h.exponent g) :=
  ⟨period_speed per, per.ext_period, fun _ => cd_speed v,
    hr.cd_ext (by decide), null v, lin v⟩

lemma d_step (s x t) : HasDerivAt (h.step g s x) (h.B g (t, h.step g s x t)) t := by
  rw [B_eq (q := (t, h.step g s x t)) (h.rad_step g s x t)]
  have a := (along v s x t).angle_velocity
  simp only [base_loc] at a
  exact a

lemma step_flow (s x t) : h.step g s x t = (odeC (h.B g)).flow s (angle x) t := by
  have sol : (odeC (h.B g)).Sol (h.step g s x) univ := fun u _ =>
    ⟨(up_one v).cd_B.contDiffAt, (d_step v s x u).hasDerivWithinAt⟩
  rw [← step_self v s x]
  exact ((odeC_good _).eq_of_sol isPreconnected_univ sol (mem_univ s) (mem_univ t)).symm

lemma step_flow' (s : ℝ) {x} (hx : rad x = 1) (t) :
    (odeC (h.B g)).flow s x t = h.step g s x t := by
  rw [step_flow v, angle_eq hx]

lemma step_jac (s x t) (hx : rad x = 1) :
    h.jac g s x t = NS.jacStep (h.B g) s t x := by
  apply EventuallyEq.fderiv_eq
  have ne : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)
  filter_upwards [eventually_ne_nhds ne] with y hy
  rw [step_flow v, angle_eq_dir hy]

lemma continuous_exponent (s x) :
    Continuous (fun t => h.exponent g (t, h.step g s x t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((up_one v).exponent (q := (t, h.step g s x t)) (h.rad_step ..)).continuousAt.comp
      (f := fun t => (t, h.step g s x t))
      (continuousAt_id.prodMk_nhds (d_step v s x t).continuousAt)

omit v [SpeedAPI] in
private lemma exp_integral {a r : ℝ → ℝ} (ca : Continuous a) (neg : ∀ u, r u < 0)
    (d : Differentiable ℝ r) (ode : ∀ u, r u * a u + deriv r u = 0) (s t : ℝ) :
    Real.exp (∫ u in s..t, a u) * r t = r s := by
  have pos u : 0 < -r u := neg_pos.mpr (neg u)
  have der (u) : HasDerivAt (fun x => -Real.log (-r x)) (a u) u := by
    have eq : a u = -(-deriv r u / -r u) := by
      rw [neg_div_neg_eq, ← neg_div, eq_div_iff (neg u).ne, mul_comm]
      exact eq_neg_of_add_eq_zero_left (ode u)
    rw [eq]
    exact (((d u).hasDerivAt.neg).log (pos u).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
      (ca.intervalIntegrable s t), neg_sub_neg, Real.exp_sub,
    Real.exp_log (pos _), Real.exp_log (pos _), neg_div_neg_eq, div_mul_cancel₀ _ (neg t).ne]

lemma rate (s x t) :
    Real.exp (∫ u in s..t, h.exponent g (u, h.step g s x u)) *
      h.facing t (h.step g s x t) = h.m g s x t * h.facing s x := by
  have eq := exp_integral (r := height g s (h.phase s x)) (continuous_exponent v s x)
    (fun u => (along v s x u).at_time.radial) (fun u => (along v s x u).at_time.dr)
    (fun u => by
      have a := (along v s x u).log_rate
      rw [base_loc] at a
      exact a) s t
  apply neg_injective
  rw [← mul_neg, ← height_time v, mul_left_comm, eq, height_self v, mul_neg]

end Flow

/-! ## Ribbon at tangency -/

section Pin
variable {K : Set (V 3)}

private def form (e : Phase) : Phase →L[ℝ] ℝ :=
  (rad e.2)⁻¹ • tautB e

private lemma dform (ne : e.2 ≠ 0) : DifferentiableAt ℝ form e :=
  (((contDiffAt_rad ne).differentiableAt one_ne_zero).comp (f := Prod.snd)
    e differentiableAt_snd |>.inv (rad_pos_iff.mpr ne).ne').smul tautB.differentiableAt

private lemma form_eq (he : rad e.2 = 1) (w : Phase) :
    form e w = taut e w := by
  rw [form, he, inv_one, one_smul]
  rfl

private lemma contact (l : Lives g s e t) (w : Phase) :
    form (pRay g s e t) (phaseD (pRay g) s e t w) = mult g s e t * form e w := by
  rw [form_eq l.rad_pRay, l.taut_pRay, mult]
  change _ = _ * ((rad e.2)⁻¹ * taut e w)
  rw [div_eq_inv_mul, mul_assoc, mul_inv_cancel_left₀ (rad_pos_iff.mpr l.start.2).ne']

private lemma center (tang : Pin.Tangency g P K e)
    (cd : ContDiffAt ℝ 2 (inputs (pRay g)) (0, e, P)) :
    ∃ f : ℝ → Phase, ∃ c > (0 : ℝ), ContDiff ℝ ∞ f ∧ f 0 = e ∧
      taut e (deriv f 0) = -1 ∧ Return c f (fun s => pRay g 0 (f s) P) := by
  obtain ⟨w, cw⟩ := tang.center
  have l := (tang.stays P).lives
  have simple : ∀ u, phaseD (pRay g) 0 e P u = u → form e u = 0 → u = 0 := by
    intro u fix ker
    rw [form_eq tang.unit] at ker
    have zero := tang.side (fun _ => u) (fun _ => fix.symm) (fun _ => ker)
      ⟨‖u‖, fun _ => le_rfl⟩
    exact congrFun zero 0
  obtain ⟨f, cf, init, der, ret⟩ := center_curve (fun x => pRay g 0 x P)
    form (fun x => mult g 0 x P) e w (cd_phase cd) (dform l.start.2)
    ((cd_phase l.mult_cd1).differentiableAt one_ne_zero)
    (l.eventually_phase.mono fun _ hx => contact hx)
    tang.fixed tang.neutral cw.fixed ((form_eq tang.unit w).trans cw.pair) simple
  exact ⟨f, _, neg_pos.mpr cw.sign, cf, init, by rw [der]; exact cw.pair, ret⟩

private lemma propagate {f : ℝ → Phase} {c : ℝ}
    (cf : ContDiffAt ℝ 2 f 0)
    (per : shift P g = g)
    (l : ∀ t, Lives g 0 (f 0) t)
    (cd : ∀ t, ContDiffAt ℝ 2 (inputs (pRay g)) (0, f 0, t))
    (ret : Return c f (fun s => pRay g 0 (f s) P))
    (t : ℝ) :
    Return c (fun s => pRay g 0 (f s) t) (fun s => pRay g 0 (f s) (t + P)) := by
  apply (ret.map cf ((cd_phase (cd P)).comp 0 cf) (cd_phase (cd t))).congr
    (EventuallyEq.refl _ _)
  filter_upwards [cf.continuousAt.eventually (l P).eventually_phase,
    cf.continuousAt.eventually (l (t + P)).eventually_phase] with s ls ls'
  change pRay g 0 (f s) (t + P) = pRay g 0 (pRay g 0 (f s) P) t
  rw [← ls.p_comp ls']
  simpa only [per, zero_add] using (pRay_shift P g 0 (pRay g 0 (f s) P) t).symm

private lemma transverse_center {f : ℝ → Phase}
    (df : DifferentiableAt ℝ f 0) (pair : taut (f 0) (deriv f 0) = -1)
    (l : Lives g 0 (f 0) t) :
    taut (pRay g 0 (f 0) t) (deriv ((fun x => pRay g 0 x t) ∘ f) 0) < 0 := by
  rw [((phaseD_deriv l.p_cd1).comp_hasDerivAt 0 df.hasDerivAt).deriv, l.taut_pRay, pair]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr l.rad_pos) (neg_lt_zero.mpr zero_lt_one)

lemma fin (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

include v

lemma hasRibbon [SpeedAPI] (per : h.Periodic g P) {pin : ℝ → V 3} {n : ℕ}
    (hr : h.Reg (n + 2 + 1)) (hg : ∀ s x, ContDiffAt ℝ (n + 2 + 1) g (h.pt s x))
    (orb : h.Orbit g pin) (tang : Pin.Tangency g P K (h.phase 0 (pin 0))) :
    Aj.HasRibbon n P (speed g) h.extGraph.r pin := by
  have two : 2 ≤ (n : ℕ∞ω) + 2 := le_add_self
  have hi : (n : ℕ∞ω) + 2 + 1 ≤ ∞ := by simp
  have top := le_self_add.trans hi
  have cd (t) : ContDiffAt ℝ (n + 2) (inputs (pRay g)) (0, h.phase 0 (pin 0), t) := by
    have l := v.lives 0 (pin 0) t
    refine l.p_cd (l.cd (le_trans (by decide) two) (top.trans_lt (by decide)).ne ?_)
    intro s _
    change ContDiffAt ℝ (n + 2 + 1) g (tx s (pRay g 0 (h.phase 0 (pin 0)) s).1)
    rw [v.invariant]
    exact hg s _
  obtain ⟨f, c, pos, cf, init, pair, ret⟩ := center tang ((cd P).of_le two)
  rw [← init] at cd pair
  have l : ∀ t, Lives g 0 (f 0) t := by rw [init]; exact v.lives _ _
  have cf₂ : ContDiffAt ℝ 2 f 0 := (cf.of_le (by decide)).contDiffAt
  let F := fun x : ℝ × ℝ => ((0 : ℝ), f x.1, x.2)
  have cF : ContDiff ℝ (n + 2) F :=
    contDiff_const.prodMk (((cf.of_le top).comp contDiff_fst).prodMk contDiff_snd)
  refine ribbon f pos (hr.cd_ext hi) per.ext_period
    (fun t => (cd t).comp (f := F) (0, t) cF.contDiffAt) ?_ ?_ ?_
    (propagate cf₂ per.metric l (fun t => (cd t).of_le two) ret)
    (fun t => transverse_center (cf₂.differentiableAt (by decide)) pair (l t))
  · intro t
    have d : ContinuousAt F (0, t) := cF.continuous.continuousAt
    exact (d.eventually (l t).eventually).mono fun _ hx => photon hx
  · intro t
    rw [init, v.invariant]
    exact fits v _ _
  · intro t
    rw [init]
    exact orb.step 0 t

end Pin

/-! ## Dynamics at tangency -/

section North
open SphereField
variable {pin src sink : ℝ → V 3} {j : ℕ} {σ : ℝ}

lemma period_face (per : h.Periodic g P) (t x) :
    h.facing (t + P) x = h.facing t x :=
  congrArg (fun b : Sheet => b.facing t x) per.sheet

lemma m_pos (v : h.Front g) (s x t) : 0 < h.m g s x t :=
  (v.lives s x t).mult_pos

private lemma epoch (pos : 0 < P) : Tendsto (fun n : ℕ => n * P) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const' pos

variable [SpeedAPI]
include v

lemma orbit_phi (o : h.Orbit g pin) : (fun t => φ (h.B g) (t, pin 0)) = pin := by
  funext t
  rw [φ, step_flow' v _ (o.rad _), o.step]

lemma fixed (o : h.Orbit g pin) (p : Periodic pin P) :
    φ (h.B g) (P, pin 0) = pin 0 :=
  (congrFun (orbit_phi v o) P).trans p.eq

lemma epoch_basin (τ : ℕ → ℝ) (ht : Tendsto (fun n => σ * τ n) atTop atTop)
    (loop : ∀ n, pin (τ n) = pin 0) {x} (hx : rad x = 1) (b : h.Basin g σ pin 0 x) :
    Tendsto (fun n => φ (h.B g) (τ n, x)) atTop (𝓝 (pin 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T, bound⟩ := b _ (half_pos he)
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
  rw [φ, step_flow' v _ hx, ← loop n]
  exact (bound _ (by rwa [sub_zero])).trans_lt (half_lt_self he)

lemma epoch_jac (τ : ℕ → ℝ) (ht : Tendsto (fun n => σ * τ n) atTop atTop)
    (a : h.Attractor g σ pin) :
    Tendsto (fun n => ‖NS.jacStep (h.B g) 0 (τ n) (pin 0)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨T, bound⟩ := a.decays _ (half_pos he)
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
  rw [Real.dist_0_eq_abs, abs_norm, ← step_jac v _ _ _ (a.orbit.rad _)]
  exact (bound 0 _ (by rwa [sub_zero])).trans_lt (half_lt_self he)

variable (per : h.Periodic g P)
include per

lemma integral (o : h.Orbit g pin) (p : Periodic pin P) :
    (∫ t in 0..P, h.exponent g (t, pin t)) = Real.log (h.m g 0 (pin 0) P) := by
  have eq := rate v 0 (pin 0) P
  simp only [o.step, p.eq] at eq
  have face : h.facing P (pin 0) = h.facing 0 (pin 0) := by
    simpa only [zero_add] using period_face per 0 (pin 0)
  rw [face] at eq
  exact Real.exp_injective ((mul_right_cancel₀ (v.face ..).ne' eq).trans
    (Real.exp_log (m_pos v ..)).symm)

def chi (h : Sheet) (g : Met) (P : ℝ) (sink : ℝ → V 3) : ℝ :=
  -Real.log (h.m g 0 (sink 0) P) / P

omit v [SpeedAPI] in
lemma chi_eq (sink : ℝ → V 3) :
    -chi h g P sink * P = Real.log (h.m g 0 (sink 0) P) := by
  rw [chi, neg_mul, div_mul_cancel₀ _ per.pos.ne', neg_neg]

variable [Sheet.RayAPI] (flow : h.PinFlow g P src sink j)
include flow

omit [SpeedAPI] in
lemma chi_pos : 0 < chi h g P sink := by
  have d : Sheet.DecayAt 1 (h.m g) sink := by
    simpa only [pow_zero, mul_one] using flow.decay 0 (Nat.zero_le _)
  have lt := (v.toValid.raw.decayAt_m_iff per flow.sinkPole.orbit flow.sink_period
    abs_one).mp d
  rw [one_mul] at lt
  exact div_pos (neg_pos.mpr (Real.log_neg (m_pos v ..) lt)) per.pos

omit [SpeedAPI] in
lemma m_epoch (s) (n : ℕ) :
    Real.exp (-chi h g P sink * (n * P)) = h.m g s (sink s) (s + n * P) := by
  have e := v.toValid.raw.orbit_m_directed per flow.sinkPole.orbit flow.sink_period abs_one s n
  simp only [one_mul] at e
  rw [mul_left_comm, chi_eq per, Real.exp_nat_mul, Real.exp_log (m_pos v ..), e]

lemma sink_rate (hj : 0 < j) : Tendsto
    (fun n : ℕ => Real.exp (-chi h g P sink * (n * P) / j) *
      ‖NS.jacStep (h.B g) 0 (-(n * P)) (sink 0)‖)
    atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have pow := pow_pos he j
  obtain ⟨T, bound⟩ := flow.decay j le_rfl _ (half_pos pow)
  filter_upwards [(epoch per.pos).eventually (eventually_ge_atTop T)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
    ← step_jac v _ _ _ (flow.sinkPole.orbit.rad _)]
  apply lt_of_pow_lt_pow_left₀ j he.le
  have pos : (0 : ℝ) < j := by exact_mod_cast hj
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ pos.ne',
    m_epoch v per flow (-(n * P)), neg_add_cancel]
  have le := bound (-(n * P)) 0 (by rwa [one_mul, zero_sub, neg_neg])
  simp only [Pi.mul_apply, Pi.pow_apply, Sheet.a, flow.sinkPole.orbit.step] at le
  exact le.trans_lt (half_lt_self pow)

lemma dynamics (hj : 0 < j) :
    NS.Dynamics (h.B g) P (src 0) (sink 0) j (chi h g P sink) := by
  have plus : Tendsto (fun n : ℕ => 1 * (n * P)) atTop atTop := by
    simpa only [one_mul] using epoch per.pos
  have minus : Tendsto (fun n : ℕ => -1 * -(n * P)) atTop atTop := by
    simpa only [neg_mul_neg] using plus
  exact {
    field := (up_one v).good
    period := period_B per
    pos := per.pos
    rad_src := flow.sourcePole.orbit.rad _
    rad_sink := flow.sinkPole.orbit.rad _
    ne := flow.ne _
    src_fixed := fixed v flow.sourcePole.orbit flow.src_period
    sink_fixed := fixed v flow.sinkPole.orbit flow.sink_period
    src_basin hx off := epoch_basin v (fun n => -(n * P)) minus
      (fun n => by simpa only [nsmul_eq_mul] using (flow.src_period.nsmul n).neg.eq)
      hx (flow.backward hx off)
    sink_basin hx off := epoch_basin v (fun n => n * P) plus
      (fun n => by simpa only [nsmul_eq_mul] using (flow.sink_period.nsmul n).eq)
      hx (flow.forward hx off)
    src_jac := epoch_jac v (fun n => -(n * P)) minus flow.sourcePole
    sink_jac := epoch_jac v (fun n => n * P) plus flow.sinkPole
    R_pos := hj
    chi_pos := chi_pos v per flow
    sink_rate := sink_rate v per flow hj }

end North

open World
include v in
lemma scene_local [SpeedAPI] [Sheet.RayAPI]
    {n : ℕ} {K : Set (V 3)} {src sink : ℝ → V 3}
    (per : h.Periodic g P)
    (hn : 1 ≤ n) (hr : h.Reg (n + 10 : ℕ))
    (hg : ContDiff ℝ (n + 10 : ℕ) g) (sliced : ∀ p, Sliced (g p))
    (bounds : ∀ s x, h.r s x ∈ Ioo rim stop)
    (flow : h.PinFlow g P src sink (n + 4))
    (tang : Pin.Tangency g P K (h.phase 0 (src 0))) :
    (h.scene g P src sink).Local n ∧
    (h.scene g P src sink).pin = src ∧
    (h.scene g P src sink).sinkPath = sink := by
  have pin : (h.scene g P src sink).pin = src := orbit_phi v flow.sourcePole.orbit
  have path : (h.scene g P src sink).sinkPath = sink := orbit_phi v flow.sinkPole.orbit
  refine ⟨{
    k_pos := hn
    P_pos := per.pos
    g_period := period_metric per
    g_cd := hg
    sliced := sliced
    Γ_period := per.ext_period
    Γ_cd := hr.cd_ext (fin _)
    bounds := ?_
    null := null v
    dyn := fun _ => dynamics v per flow (Nat.succ_pos _)
    int_src := ?_
    int_sink := ?_
    ribbon := ?_ }, pin, path⟩
  · intro q hq
    change h.extGraph.r q ∈ _
    rw [Sheet.ext_radius hq]; exact bounds ..
  · rw [pin]
    refine (integral v per flow.sourcePole.orbit flow.src_period).trans ?_
    rw [Sheet.m, tang.neutral, Real.log_one]
  · rw [path]
    exact (integral v per flow.sinkPole.orbit flow.sink_period).trans (chi_eq per sink).symm
  · have le : ((n + 5 : ℕ) : ℕ∞ω) + 2 + 1 ≤ (n + 10 : ℕ) := by
      exact_mod_cast (show n + 5 + 2 + 1 ≤ n + 10 by omega)
    rw [pin]
    exact hasRibbon v per (hr.of_le le) (fun _ _ => (hg.of_le le).contDiffAt)
      flow.sourcePole.orbit tang

/-! ## Clamp -/

variable (per : h.Periodic g P)
include v per

lemma width :
    ∃ w > 0, ∀ p, |h.extGraph.gap p| ≤ w → Regular g p := by
  refine v.toValid.ext_reg.uniform_collar per.pos (Graph.periodic_gap per.ext_period) ?_ ?_
  · intro p
    rw [← regular_shift, per.metric]
  · intro p hp
    apply Regular.eventually
    rw [← proj_eq hp]
    exact v.toValid.ext_regular (q := base p) (rad_angle _)

variable [SpeedAPI]

lemma clamp_pin [Sheet.RayAPI] [BarrierAPI] {K : Set (V 3)} {src sink : ℝ → V 3}
    (hr : h.Reg 6) (hg : ∀ s x, ContDiffAt ℝ 6 g (h.pt s x))
    (flow : h.PinFlow g P src sink 1) (tang : Pin.Tangency g P K (h.phase 0 (src 0))) :
    h.Clamp g 1 := by
  have u : Up h g 3 := up v (by decide) (by decide) (hr.of_le (by decide))
    (fun s x => (hg s x).of_le (by decide))
  have dyn := dynamics v per flow (by decide)
  have neg : (∫ t in 0..P, h.exponent g (t, SphereField.φ (h.B g) (t, sink 0))) < 0 := by
    simp_rw [show ∀ t, SphereField.φ (h.B g) (t, sink 0) = sink t from
      congrFun (orbit_phi v flow.sinkPole.orbit)]
    rw [integral v per flow.sinkPole.orbit flow.sink_period, ← chi_eq per]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr dyn.chi_pos) per.pos
  have stream := Aj.stream_of_dynamics (n := 3) dyn le_rfl u.good (period_exponent per)
    (fun _ => u.exponent) neg
  rw [orbit_phi v flow.sourcePole.orbit] at stream
  obtain ⟨L, D, gauge⟩ := stream.exists_gauge (linearization v per (hr.of_le (by decide)))
    (hasRibbon v per hr hg flow.sourcePole.orbit tang)
  obtain ⟨w, hw, reg⟩ := width v per
  intro ε he
  obtain ⟨δ, hd, cl⟩ := gauge.clamp per.pos (by decide)
    (v.reg.cd_ext (by decide)) per.ext_period (fun _ => pos v) hw
    (fun p hp => ⟨(reg p hp.le).cd.of_le (by decide), (reg p hp.le).sliced_near⟩) ε he
  rw [h.ext_gap] at cl
  refine ⟨δ, hd, fun x y causal _ => ?_⟩
  rw [one_mul, one_mul]
  exact cl x y (causal rfl)

/-! ## Strict beads

For strict decay, adjust radial height by the mean gauge. Linearization
now gives a strict linear margin for the level barriers. Smooth them
and deduce clamping as well. No finite-past property is used.
-/

variable {σ : ℝ}

omit [SpeedAPI] in
lemma face_bounds :
    ∃ b > 0, ∃ B > 0, ∀ s x, rad x = 1 → h.facing s x ∈ Icc b B := by
  let f (q : X) := h.facing q.1 q.2
  have p : Periodic f (P, 0) := by
    rintro ⟨s, x⟩
    rw [Prod.mk_add_mk, add_zero]
    exact period_face per s x
  have c (q : X) (hq : rad q.2 = 1) : ContinuousAt f q :=
    ((v.reg q.1 hq).snd.dotProduct
      ((contDiffAt_angle (qne hq)).comp (f := Prod.snd) q contDiffAt_snd)).continuousAt
  obtain ⟨b, hb, lo⟩ := Aj.cyl_min per.pos c p (fun _ _ => v.face ..)
  obtain ⟨a, ha, hi⟩ := Aj.cyl_min per.pos (L := fun q => (f q)⁻¹)
    (fun q hq => (c q hq).inv₀ (v.face ..).ne')
    (p.comp (·⁻¹)) (fun _ _ => inv_pos.mpr (v.face ..))
  exact ⟨b, hb, a⁻¹, inv_pos.mpr ha, fun s x hx =>
    ⟨lo (s, x) hx, (le_inv_comm₀ (v.face ..) ha).mpr (hi (s, x) hx)⟩⟩

lemma window (decay : Sheet.Decay σ (h.m g)) :
    ∃ T > 0, ∀ s x t, rad x = 1 → T ≤ σ * (t-s) →
      (∫ u in s..t, h.exponent g (u, h.step g s x u)) < 0 := by
  obtain ⟨b, hb, B, hB, f⟩ := face_bounds v per
  obtain ⟨ε, he, small⟩ := exists_between (div_pos hb hB)
  obtain ⟨T, bound⟩ := decay ε he
  refine ⟨max T 1, zero_lt_one.trans_le (le_max_right ..), fun s x t hx le => ?_⟩
  apply Real.exp_lt_one_iff.mp
  apply (mul_lt_mul_iff_of_pos_right (v.face t (h.step g s x t))).mp
  rw [rate v, one_mul]
  exact (mul_le_mul (bound s x t hx ((le_max_left ..).trans le)) (f s x hx).2
    (v.face ..).le he.le).trans_lt
      (((lt_div_iff₀ hB).mp small).trans_le (f _ _ (h.rad_step ..)).1)

lemma strict_gauge (sign : σ = 1 ∨ σ = -1) (decay : Sheet.Decay σ (h.m g)) :
    ∃ L, ContDiff ℝ 1 L ∧ Periodic L (P, 0) ∧ (∀ q, 0 < L q) ∧
      ∀ q : X, rad q.2 = 1 → σ * Aj.rate (h.B g) (h.exponent g) L q < 0 := by
  obtain ⟨T, ht, neg⟩ := window v per decay
  have b := (up_one v).good
  refine Aj.strictGauge b (period_B per) (fun _ => (up_one v).exponent)
    (fun t x _ => by simpa only [Prod.mk_add_mk, add_zero] using period_exponent per (t, x))
    ht ?_
  intro t x hx
  cases sign with
  | inl eq =>
    subst σ
    have hy := b.rad_flow (mem_univ t) (mem_univ (t-T)) hx
    have n := neg (t-T) _ t hy (by rw [one_mul, sub_sub_cancel])
    simp_rw [← step_flow' v _ hy, b.flow_flow (mem_univ t) (mem_univ (t-T))
      (mem_univ _) hx] at n
    rwa [one_mul]
  | inr eq =>
    subst σ
    rw [neg_one_mul, ← intervalIntegral.integral_symm]
    simp_rw [step_flow' v _ hx]
    exact neg t _ _ hx (by rw [neg_one_mul]; rarith)

def shell (h : Sheet) (σ : ℝ) (L : X → ℝ) (s : ℝ) (q : X) : ℝ :=
  h.extGraph.r q - σ * s * L q

variable {L : X → ℝ}

omit v [SpeedAPI] in
lemma shell_period (lp : Periodic L (P, 0)) (σ s : ℝ) :
    Periodic (shell h σ L s) (P, 0) :=
  per.ext_period.sub (lp.comp (σ * s * ·))

lemma slope (cl : ContDiff ℝ 1 L) (lp : Periodic L (P, 0)) (pos : ∀ q, 0 < L q)
    (neg : ∀ q : X, rad q.2 = 1 → σ * Aj.rate (h.B g) (h.exponent g) L q < 0) :
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      Aj.res (speed g) (shell h σ L s) q ≤ c * s := by
  let F (q : X) (s : ℝ) := Aj.res (speed g) (shell h σ L s) q
  let d (q : X) := -σ • ((0 : X), L q, fderiv ℝ L q)
  let J (q : X) (s : ℝ) := h.extGraph.jet q + s • d q
  have J0 (q) : J q 0 = h.extGraph.jet q := by simp only [J, zero_smul, add_zero]
  have cd : Continuous d :=
    (continuous_const (y := -σ)).smul ((continuous_const (y := (0 : X))).prodMk
      (cl.continuous.prodMk (cl.continuous_fderiv one_ne_zero)))
  have eq (q) : F q = speed g ∘ J q := by
    funext s
    have dg := (v.reg.cd_ext (by decide)).differentiable (by decide) q
    have dl := cl.differentiable one_ne_zero q
    have j : J q s = h.extGraph.jet q - (σ * s) • ((0 : X), L q, fderiv ℝ L q) := by
      dsimp only [J, d]
      rw [smul_smul, mul_neg, mul_comm, sub_eq_add_neg]
      exact congrArg _ (neg_smul (σ * s) ((0 : X), L q, fderiv ℝ L q))
    rw [comp_apply, j]
    apply congrArg (speed g)
    rw [RadGraph.jet, Prod.smul_mk, smul_zero, Prod.smul_mk, Prod.mk_sub_mk, sub_zero,
      Prod.mk_sub_mk]
    exact Prod.ext rfl (Prod.ext rfl
      (dg.hasFDerivAt.sub (dl.hasFDerivAt.const_mul (σ * s))).fderiv)
  have left (q : X) (hq : rad q.2 = 1) :
      fderiv ℝ (speed g) (J q 0) (d q) < 0 := by
    have n := mul_neg_of_neg_of_pos (neg q hq) (pos q)
    rw [Aj.rate, mul_assoc, sub_mul, div_mul_cancel₀ _ (pos q).ne'] at n
    dsimp only [d]
    rw [J0, map_smul, lin v q hq, smul_eq_mul]
    rarith [n]
  have ev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ q : X, rad q.2 = 1 →
      DifferentiableAt ℝ (F q) z.1 ∧ deriv (F q) z.1 < z.2 := by
    refine Aj.cycle_eventually per.pos ?_ ?_
    · intro z q
      have p : F (q + (P, 0)) = F q := funext fun s =>
        Aj.period_res (period_speed per) (shell_period per lp σ s) q
      dsimp only
      rw [p]
    intro q hq
    have cj : Continuous (fun z : (ℝ × ℝ) × X => J z.2 z.1.1) :=
      ((continuous_iff_continuousAt.mpr
        (fun x => ((up_one v).jet x).continuousAt)).comp continuous_snd).add
          (continuous_fst.fst.smul (cd.comp continuous_snd))
    have c : ContDiffAt ℝ 2 (speed g) (J q 0) := by rw [J0]; exact cd_speed v hq
    have t := cj.tendsto (0, q)
    have ct : ContinuousAt (fun z : (ℝ × ℝ) × X =>
        fderiv ℝ (speed g) (J z.2 z.1.1) (d z.2)) (0, q) :=
      ((c.continuousAt_fderiv (by decide)).comp (x := ((0 : ℝ × ℝ), q))
        (f := fun z : (ℝ × ℝ) × X => J z.2 z.1.1) cj.continuousAt).clm_apply
        (cd.comp continuous_snd).continuousAt
    filter_upwards [t.eventually (c.eventually (by decide)),
      ct.eventually_lt continuousAt_fst.snd (left q hq)] with ⟨⟨s, a⟩, x⟩ c lt _
    have hJ : HasDerivAt (J x) (d x) s := by
      simpa only [one_smul] using
        (((hasDerivAt_id' s).smul_const (d x)).const_add (h.extGraph.jet x))
    have der := (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s hJ
    rw [eq]
    exact ⟨der.differentiableAt, der.deriv.trans_lt lt⟩
  obtain ⟨δ, hd, bound⟩ := Metric.eventually_nhds_iff.mp ev
  obtain ⟨c, hc, lt⟩ := exists_between hd
  refine ⟨-c, neg_lt_zero.mpr hc, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with s hs q hq
  have good (u) (hu : u ∈ Icc 0 s) := bound (y := (u, -c)) (by
    simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hc, abs_of_nonneg hu.1, lt]
      using hu.2.trans_lt hs.2) q hq

  obtain ⟨u, hu, der⟩ := exists_deriv_eq_slope (F q) hs.1
    (fun u hu => (good u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (good u (Ioo_subset_Icc_self hu)).1.differentiableWithinAt)
  have f0 : F q 0 = 0 := by rw [eq, comp_apply, J0, null v q hq]
  rw [f0, sub_zero, sub_zero] at der
  exact ((div_lt_iff₀ hs.1).mp (der.symm.trans_lt (good _ (Ioo_subset_Icc_self hu)).2)).le

structure Pearl (h : Sheet) (g : Met) (P σ ε : ℝ) (G : RadGraph) : Prop where
  reg : G.Reg ∞ univ
  cd : ContDiff ℝ ∞ G.r
  period : Periodic G.r (P, 0)
  near (q : X) : rad q.2 = 1 → σ * (h.extGraph.r q - G.r q) ∈ Ioo 0 ε
  regular (q : X) : rad q.2 = 1 → Regular g (G.pt q)
  strict (q : X) : rad q.2 = 1 → speed g (G.jet q) < 0

lemma pearl (sign : σ = 1 ∨ σ = -1)
    (cl : ContDiff ℝ 1 L) (lp : Periodic L (P, 0)) (lp' : ∀ q, 0 < L q)
    (sl : ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      Aj.res (speed g) (shell h σ L s) q ≤ c * s)
    (ε : ℝ) (he : 0 < ε) :
    ∃ G, Pearl h g P σ ε G := by
  obtain ⟨c, hc, bound⟩ := sl
  obtain ⟨w, hw, collar⟩ := width v per
  have place_reg {q : X} (hq : rad q.2 = 1) {r : ℝ} (hr : 0 < r)
      (hy : σ * (h.extGraph.r q - r) ∈ Ioo 0 (min w ε)) :
      Regular g (place q r) := by
    apply collar
    rw [gap, rad_place q hr, base_place hq hr, abs_sub_comm]
    have one : |σ| = 1 := by rcases sign with rfl | rfl <;> simp
    rw [← one_mul |h.extGraph.r q - r|, ← one, ← abs_mul, abs_of_pos hy.1]
    exact ((lt_min_iff.mp hy.2).1).le
  have cd := (v.reg.cd_ext (by decide)).of_le (m := 1) (by decide)
  have coarse : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      0 < shell h σ L s q ∧ s * L q < min w ε := by
    refine Aj.cycle_eventually per.pos ?_ ?_
    · intro s q
      dsimp only
      rw [shell_period per lp σ s q, lp q]
    · intro q hq
      have cs : Continuous (uncurry (shell h σ L)) :=
        (cd.continuous.comp continuous_snd).sub ((continuous_const.mul continuous_fst).mul
          (cl.continuous.comp continuous_snd))
      have cm : Continuous (fun z : ℝ × X => z.1 * L z.2) :=
        continuous_fst.mul (cl.continuous.comp continuous_snd)
      filter_upwards [(cs.tendsto (0, q)).eventually (eventually_gt_nhds (b := 0)
          (by simpa [uncurry, shell] using pos v hq)),
        (cm.tendsto (0, q)).eventually (eventually_lt_nhds (b := min w ε)
          (by simpa using lt_min hw he))] with x hx hx' _ using ⟨hx, hx'⟩
  have right : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, bound, ok⟩ :=
    (right.and (bound.and (coarse.filter_mono nhdsWithin_le_nhds))).exists
  let U := shell h σ L s
  have cu : ContDiff ℝ 1 U := cd.sub (contDiff_const.mul cl)
  let M (z : Jet) := 0 < z.2.1 ∧ σ * (h.extGraph.r z.1 - z.2.1) ∈ Ioo 0 (min w ε) ∧
    speed g z < 0
  have p (q y) : M (q + (P, 0), y) = M (q, y) := by
    dsimp only [M]
    rw [per.ext_period q, period_speed per]
  have near (q : X) (hq : rad q.2 = 1) : ∀ᶠ z in 𝓝 (q, Aj.jet U q), M z := by
    have pos : 0 < U q := (ok q hq).1
    have hy : σ * (h.extGraph.r q - U q) ∈ Ioo 0 (min w ε) := by
      dsimp only [U, shell]
      rw [sub_sub_cancel, ← mul_assoc, ← mul_assoc,
        show σ * σ = 1 by rcases sign with rfl | rfl <;> simp, one_mul]
      exact ⟨mul_pos hs (lp' _), (ok q hq).2⟩
    have reg := place_reg hq pos hy
    have cs : ContinuousAt (speed g) (q, Aj.jet U q) :=
      (speed_cd (by decide) (qne hq) pos reg.cd reg.sliced _).continuousAt
    have neg : speed g (q, Aj.jet U q) < 0 :=
      (bound q hq).trans_lt (mul_neg_of_neg_of_pos hc hs)
    have cn : Continuous (fun z : Jet => σ * (h.extGraph.r z.1 - z.2.1)) :=
      continuous_const.mul ((cd.continuous.comp continuous_fst).sub continuous_snd.fst)
    exact ((continuous_snd.fst.tendsto (q, Aj.jet U q)).eventually (eventually_gt_nhds pos)).and
      (((cn.tendsto (q, Aj.jet U q)).eventually (isOpen_Ioo.mem_nhds hy)).and
        (cs.eventually (eventually_lt_nhds neg)))
  obtain ⟨R, a, -, cr, pr, good⟩ := Aj.smooth_below per.pos cu
    (shell_period per lp σ s) M p near
  let G : RadGraph := ⟨R⟩
  exact ⟨G, {
    reg := ⟨fun {s x} _ hx => (good (s, x) hx).1.1, fun _ _ => cr.contDiffAt⟩
    cd := cr
    period := pr
    near q hq :=
      let r := (good q hq).1.2.1
      ⟨r.1, (lt_min_iff.mp r.2).2⟩
    regular q hq := by
      rw [← place_pt G hq]
      exact place_reg hq (good q hq).1.1 (good q hq).1.2.1
    strict q hq := (good q hq).1.2.2 }⟩

omit v per

namespace Pearl
variable {ε : ℝ} {G : RadGraph} (p : Pearl h g P σ ε G)
include p

omit [SpeedAPI] in
lemma at_gap {z} (hz : G.gap z = 0) : Regular g z := by
  rw [← proj_eq hz]
  exact p.regular (base z) (rad_angle _)

omit [SpeedAPI] in
lemma regularNear : G.RegularNear g univ :=
  fun _ _ hz => ⟨(p.at_gap hz).cd.of_le (by decide), (p.at_gap hz).sliced_near⟩

lemma temporal {z} (hz : G.gap z = 0) :
    (Cone.ofSlice (g z)).temporal (grad G.gap z) := by
  have hq : rad (base z).2 = 1 := rad_angle _
  have neg := p.strict _ hq
  rw [← proj_eq hz]
  have hs := (p.regular _ hq).sliced
  intro v hv ne
  rw [grad_dot]
  exact (mul_pos (neg_pos.mpr neg) (hs.causal_pos hv ne)).trans_le
    ((speed_le_iff hq (p.reg.pos (mem_univ _) hq)
      (p.cd.differentiable (by decide) _) hs).mp le_rfl v hv)

lemma outflow : G.Outflow g univ :=
  (outflow_iff (p.reg.of_le (by decide)) (fun _ _ hx => (p.regular _ hx).sliced)).mpr
    fun _ _ hx => (p.strict _ hx).le

include v per in
lemma clamp [BarrierAPI] (sign : σ = 1 ∨ σ = -1) :
    ∃ δ > 0, ∀ x y,
      (σ = 1 → (Lor.ofSlice g).Causal univ x y) →
      (σ = -1 → (Lor.ofSlice g).Causal univ y x) →
      σ * h.gap y ≤ -ε → σ * h.gap x ≤ -δ := by
  let f (q) := σ * (h.extGraph.r q - G.r q)
  have c : Continuous f := continuous_const.mul
    ((v.reg.cd_ext (by decide)).continuous.sub p.cd.continuous)
  obtain ⟨δ, hd, lo⟩ := Aj.cyl_min per.pos (fun _ _ => c.continuousAt)
    ((per.ext_period.sub p.period).comp (σ * ·)) (fun _ hx => (p.near _ hx).1)
  have diff (z) : σ * (G.gap z - h.gap z) ∈ Ico δ ε := by
    rw [← h.ext_gap, gap, gap, sub_sub_sub_cancel_left]
    have hq : rad (base z).2 = 1 := rad_angle _
    exact ⟨lo _ hq, (p.near _ hq).2⟩
  have barrier {x y} (causal : (Lor.ofSlice g).Causal univ x y) :=
    p.outflow.causal_gap (p.reg.of_le (by decide)) p.regularNear (fun _ _ => trivial) causal
  refine ⟨δ, hd, fun x y fwd bwd hy => ?_⟩
  rcases sign with rfl | rfl
  · have hy' : G.gap y ≤ 0 := by rarith [hy, (diff y).2]
    rarith [(barrier (fwd rfl)).2 hy', (diff x).1]
  · have hy' : 0 ≤ G.gap y := by rarith [hy, (diff y).2]
    have hx' : 0 ≤ G.gap x := le_of_not_gt (mt (barrier (bwd rfl)).1 hy'.not_gt)
    rarith [hx', (diff x).1]

end Pearl

include v per in
lemma beads [BarrierAPI] (sign : σ = 1 ∨ σ = -1) (decay : Sheet.Decay σ (h.m g)) :
    h.Beads g P σ := by
  obtain ⟨L, c, period, pos, neg⟩ := strict_gauge v per sign decay
  have sl := slope v per c period pos neg
  refine ⟨?_, ⟨L, c, period, pos, sl⟩, ?_⟩
  · intro ε he
    obtain ⟨G, p⟩ := pearl v per sign c period pos sl ε he
    exact p.clamp v per sign
  · intro ε he
    obtain ⟨G, p⟩ := pearl v per sign c period pos sl ε he
    refine ⟨G, p.cd, p.period, p.reg, ?_, fun _ hz => ⟨p.at_gap hz, p.temporal hz⟩⟩
    intro s x hx
    have n := p.near (s, x) hx
    rwa [Sheet.ext_radius (q := (s, x)) hx] at n

public theorem makeBridgeAPI [BarrierAPI] [Sheet.RayAPI] : Sheet.BridgeAPI where
  null v := null v
  outflow v := outflow v
  field v := (up_one v).good
  step_flow v := step_flow v
  step_jac v := step_jac v
  rate v := rate v
  beads v per := beads v per
  clamp_pin v per := clamp_pin v per
  scene_local v per := scene_local v per

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Bridge.makeBridgeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Bridge
