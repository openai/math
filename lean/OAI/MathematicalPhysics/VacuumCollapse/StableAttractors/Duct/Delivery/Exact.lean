module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDelivery
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLyapunov
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysFlagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Action.FourthRaysLeg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath

/-!
# Exact duct transport and single-point cap estimates

* Shift identities
* WKB operator
* Duct generator law and flag transmission
* After stripping gain, the two subsidiary generators
* Cap plumbing, gain estimates
* Boundedness (ordinary and cap) of subsidiary generator and forward damping

Notation used in this folder:
* `Perfect`, `Weather`, `Window` for local and segment exact hypotheses only
* `Side` for the two subsidiary systems; `Side.P` their propagators after
  removing gain, `M` per-cylinder generator and `G` per-clock
* `port`, `route` to compose caps along endpoint/label projections
* `Wide` for all hypotheses of long propagation
* `cost` joint time/label for a pair; `cap3` for a triple

The gain-stripped auxiliary generator does **not** see the full
metric derivative; it only sees it through constraint tension.
This is what keeps it bounded (also at cap costs, using
interpolation to renew all derivative estimates of that tension).
No parallel-transport boundedness in ordinary gauge is needed here;
for short backwards distances in cylinder time, we can just use
the bounded generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open ER Fourth Ep
open scoped Matrix Matrix.Norms.Elementwise

open StableAttractors.Extensions
open scoped Dominance Est VDom

/-! ## The principal and first-order coefficients -/

section
variable (k : Shape) (s : Frozen) (g : TenF)

lemma prin (x : X 4) : (k.wave s g x).p = wp (g x) := by cases k <;> rfl

/-- First-order coefficient before scalar normalization. -/
def rawFirst (g u : Ten ℝ) (p : Four (Ten ℝ)) (a : Aux ℝ) :
    Four (k.Idx → ℝ) → k.Idx → ℝ :=
  match k with
  | .red => Raw.eFirst g u p a
  | .x => Raw.xFirst u a (Raw.C g u p a)
  | .c => Raw.cFirst g u a (Raw.C g u p a)

lemma b_eq (x : X 4) (i : Fin 4) (j l : k.Idx) :
    (k.wave s g x).b i j l =
    -normalizer (g x) * rawFirst k (g x) (invTen (g x)) (grad4 g x) (s.a x)
      (Pi.single i (Pi.single l 1)) j := by
  cases k <;> rfl

end

/-! ## Period shifts -/

private lemma transport_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Wave.LinearEq ι) (e : Bool) {t : ℝ}
    (hp : ∀ x, (L (x + X.cons t 0)).p = (L x).p)
    (hb : ∀ x, (L (x + X.cons t 0)).b = (L x).b)
    (u v : ℝ) (z : Ray.Phase 3) :
    Wave.transport L e (u+t) (v+t) z = Wave.transport L e u v z := by
  have p x : L.prin (x + X.cons t 0) = L.prin x := hp x
  have dell i x : Wave.ellDer L.prin i (x + X.cons t 0) = Wave.ellDer L.prin i x :=
    (Function.Periodic.comp p Wave.WP.ell).pd i x
  have gen x ξ : Wave.gen L (x + X.cons t 0) ξ = Wave.gen L x ξ := by
    simp only [Wave.gen, Wave.speedDer, hp, hb, p, dell]
  have event r (w : Ray.Phase 3) :
      Ray.event (r+t) w = Ray.event r w + X.cons t 0 := by
    exact X.cons_add_time r t w.1
  have ham r : Wave.ham L.prin e (r+t) = Wave.ham L.prin e r := by
    funext w
    rw [Wave.ham, Wave.ham, event, p]
  have traj r : Wave.traj L.prin e (u+t) (r+t) z = Wave.traj L.prin e u r z :=
    congrFun (Ode.flow_shift fun x => congrArg Ray.hamil (ham x)) z
  unfold Wave.transport
  refine congrFun (Ode.flow_shift ?_) _
  intro r
  funext M
  rw [traj, Wave.bmat, event, hp, gen]
  rfl

section Shift

variable (d : Duct) {t : ℝ} {s : Frozen} {g : TenF}
  (hg : ∀ x, g (x + X.cons t 0) = g x) (hs : ∀ x, s.a (x + X.cons t 0) = s.a x)

include hg
lemma bulk_shift (q : X 4) :
    (d.shift t).bulk g (q + X.cons t 0) = d.bulk g q := by
  simp only [bulk, shift_emb, shift_cov, shift_speed, hg]

include hs
private lemma b_shift (k : Shape) (x : X 4) :
    (k.wave s g (x + X.cons t 0)).b = (k.wave s g x).b := by
  have gp : grad4 g (x + X.cons t 0) = grad4 g x := funext (fun i => Function.Periodic.pd hg i x)
  ext
  rw [b_eq, b_eq, gp, hg, hs]

lemma gen_shift (k : Shape) (q : X 4) :
    (d.shift t).gen k s g (q + X.cons t 0) = d.gen k s g q := by
  have dp i j x :
      pds [i, j] (d.shift t).phase (x + X.cons t 0) = pds [i, j] d.phase x := by
    rw [← funext (d.shift_phase t), pds_comp_add_right]
  simp only [gen, bulk_shift d hg, shift_emb, shift_cov, prin, hg, dp, b_shift hg hs]

lemma prop_shift (k : Shape) (u v : ℝ) (x : X 3) :
    (d.shift t).prop k s g (u+t) (v+t) x = d.prop k s g u v x := by
  have hp z : (k.wave s g (z + X.cons t 0)).p = (k.wave s g z).p := by rw [prin, prin, hg]
  simp only [prop, det, X.cons_add_time, Action.R]
  rw [shift_jac_emb, shift_jac_emb, shift_cyl, shift_cyl, shift_speed, shift_speed, shift_emb,
    shift_pose, transport_shift _ _ hp (b_shift hg hs k)]

end Shift

/-! ## Clock variation -/

section
variable {d : Duct} {g : TenF} {q : X 4} (h : d.Works (tensor g) q)
include h

local notation "p" => (d.emb q)
local notation "ξ" => (d.cov (d.emb q))

lemma wp_ell :
    (wp (g p)).ell = ((tensor g p).inv 0 0)⁻¹ • (tensor g p).inv :=
  h.temporal.ell_wpOf

lemma bulk_eq :
    d.bulk g q = 2 * (((tensor g p).inv 0 0)⁻¹ * d.k (tensor g) p 0) / d.speed q := by
  dsimp only [bulk]
  rw [wp_ell h, Mat.smul_mv]
  rfl

lemma bulk_negative : d.bulk g q < 0 := by
  rw [bulk_eq h]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two
    (mul_neg_of_neg_of_pos (inv_neg''.mpr h.temporal.inv_zero_neg) h.future)) h.speed

lemma tangent :
    (2 : ℝ) • (wp (g p)).ell.mv ξ = d.bulk g q • pd 0 d.emb q := by
  rw [bulk_eq h, wp_ell h, Mat.smul_mv]
  change (2 : ℝ) • (_ • d.k (tensor g) p) = _
  conv_lhs => rw [h.tangent]
  rw [smul_smul, smul_smul]
  congr 1
  ring

lemma vel_ne : (wp (g p)).ell.mv ξ 0 ≠ 0 := by
  have a := bulk_negative h
  dsimp only [bulk] at a
  exact right_ne_zero_of_mul (div_ne_zero_iff.mp a.ne).1

variable (k : Shape) (s : Frozen)
local notation "A" => (k.wave s g)

private lemma wkb_ell :
    WKB.ell 1 ((A) p).p = (wp (g p)).ell := by
  rw [prin]
  exact WKB.ell_one _ h.temporal.wpOf_good.1

private lemma gen_vec (z : k.Idx → ℂ) :
    let dv := ∑ i, ∑ j, ((A) p).p.ell i j * pds [i, j] d.phase p
    d.bulk g q • ((d.gen k s g q).map Complex.ofReal *ᵥ z) =
      (fun l => ∑ i, ∑ j, (ξ i * ((A) p).low (some i) l j) • z j) - dv • z := by
  intro dv
  have cancel :
      d.bulk g q • d.gen k s g q =
        (∑ i, ξ i • ((A) p).b i) - dv • (1 : Matrix _ _ ℝ) :=
    smul_inv_smul₀ (bulk_negative h).ne _
  funext l
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have e j :
      d.bulk g q * d.gen k s g q l j =
        (∑ i, ξ i * ((A) p).low (some i) l j) - dv * (if l = j then 1 else 0) := by
    have r := congrArg (fun m : Matrix _ _ ℝ => m l j) cancel
    simpa [Matrix.sum_apply, Matrix.one_apply, Wave.Coeff.b] using r
  rw [Finset.smul_sum]
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, e]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite, ite_mul]

variable (hb : DifferentiableAt ℝ d.back (d.emb q))
include hb

omit h in
private lemma wkb_cov : WKB.cov d.phase p = ξ :=
  funext (pd_phase p hb)

private lemma wkb_eik :
    WKB.eik 1 A d.phase p = 0 := by
  rw [WKB.eik, wkb_cov hb, wkb_ell h, wp_ell h, Mat.smul_bil, h.eik, smul_zero]

variable (he : DifferentiableAt ℝ d.emb q)
include he

private lemma wkb_T {B : X 4 → k.Idx → ℂ} (hB : DifferentiableAt ℝ B p) :
    WKB.T A d.phase B p = d.bulk g q • (pd 0 (B ∘ d.emb) q -
      (d.gen k s g q).map Complex.ofReal *ᵥ B p) := by
  have e : (∑ i, (2 * (wp (g p)).ell.mv ξ i) • pd i B p)
      = d.bulk g q • pd 0 (B ∘ d.emb) q := by
    rw [Function.comp_def, pd_comp _ hB he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    exact congrArg (· • pd i B p) (congrFun (tangent h) i)
  dsimp only [WKB.T, WKB.trans]
  rw [smul_sub, gen_vec h, wkb_ell h, wkb_cov hb, e,
    ← prin k s g p]
  abel

/-- Transport operator in clock form after conjugation by carrier. -/
lemma wkb_point (hp : CAt 2 d.phase p)
    (B : X 4 → k.Idx → ℂ) (m : ℝ) (hB : CAt 2 B p) :
    let w := fun z => Complex.exp (Complex.I * m * d.phase z)
    let L := fun F => pds [0, 0] F p - ((A) p).acc F p
    L (fun z => w z • B z) = w p • (L B +
      (Complex.I * m * d.bulk g q) •
        (pd 0 (B ∘ d.emb) q - (d.gen k s g q).map Complex.ofReal *ᵥ B p)) := by
  by_cases hm : m = 0
  · simp [hm]
  refine (WKB.single_wave A hp hB (wkb_eik h k s hb) hm).trans ?_
  have mn : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
  rw [WKB.Q, wkb_T h k s hb he (hB.differentiableAt (by decide)),
    mul_smul, smul_add (Complex.I * (m : ℂ)), smul_inv_smul₀ mn, add_comm,
    ← IsScalarTower.algebraMap_smul ℂ (d.bulk g q), smul_smul]
  rfl

end

open _root_.Filter Set Topology

/-! ## Local hypotheses and divergence -/

/-- Local continuity and physical scaling needed along rays. -/
def Weather (s : Frozen) (p : X 4) : Prop :=
  CAt 0 s.a p ∧ Raw.z (s.a p) = -dtCov

/-- Local duct conditions for exact calculations. -/
structure Perfect (d : Duct) (g : TenF) (q : X 4) : Prop where
  works : ∀ᶠ q' in 𝓝 q, d.Works (tensor g) q'
  emb : CAt 2 d.emb q
  back : CAt 2 d.back (d.emb q)
  jac : (jac d.emb q).det ≠ 0
  speed : CAt 1 d.speed q
  det : DifferentiableAt ℝ d.det q
  phase : CAt 2 d.phase (d.emb q)

namespace Perfect

variable {d : Duct} {g : TenF} {q : X 4} (h : Perfect d g q)
include h

lemma ok : d.Works (tensor g) q := h.works.self_of_nhds

lemma pos : 0 < d.det q := div_pos (abs_pos.mpr h.jac) h.ok.speed

local notation "p" => (d.emb q)
local notation "ξ" => (d.cov (d.emb q))

variable (k : Shape) (f : Frozen)
local notation "L" => (k.wave f g)

omit h in
private lemma corr : (L).prin = Wave.wpOf ∘ tensor g :=
  funext (prin k f g)

private lemma diff : DifferentiableAt ℝ (L).prin p := by
  have t : TemporalAt 2 (tensor g) p := by
    rw [← h.ok.flow_event]
    exact h.ok.flows.good.metric
  exact (Wave.MatchesWP.of_eq t
    (Eventually.of_forall (prin k f g))).c2.differentiableAt (by decide)

private lemma cov : Wave.phaseCov d.phase p = ξ :=
  funext (pd_phase _ (h.back.differentiableAt (by decide)))

private lemma nez : ((L).prin p).ell.mv (Wave.phaseCov d.phase p) 0 ≠ 0 := by
  rw [h.cov, corr]
  exact vel_ne h.ok

private lemma near_cov : ∀ᶠ y in 𝓝 p, Wave.phaseCov d.phase y = d.cov y := by
  have r : ContDiffAt ℝ 1 d.back p := h.back.of_le (by decide)
  filter_upwards [r.eventually (by decide)] with y ry
  exact funext (pd_phase y (ry.differentiableAt (by decide)))

private lemma wave_eik : (fun y =>
    ((L).prin y).ell.bil (Wave.phaseCov d.phase y) (Wave.phaseCov d.phase y))
      =ᶠ[𝓝 p] (fun _ => 0) := by
  have hw := h.works
  rw [← h.ok.back_eq] at hw
  filter_upwards [h.near_cov, h.ok.fwd, h.back.continuousAt hw] with y hy fwd wk
  rw [hy, corr, ← show d.emb (d.back y) = y from fwd]
  change (wp (g _)).ell.bil _ _ = 0
  rw [wp_ell wk, Mat.smul_bil, wk.eik, smul_zero]

/-- Embedding follows phase velocity, up to clock rate. -/
private lemma integrate : ∀ᶠ r in 𝓝 q,
    pd 0 d.emb r = d.speed r • Wave.phaseVel (L).prin d.phase (d.emb r) := by
  filter_upwards [h.works, h.emb.continuousAt h.near_cov] with r w e
  dsimp only [Wave.phaseVel]
  rw [e, corr]
  let v := (wp (g (d.emb r))).ell.mv (d.cov (d.emb r))
  change pd 0 d.emb r = d.speed r • (v 0)⁻¹ • v
  apply smul_right_injective _ (bulk_negative w).ne
  dsimp only
  rw [← tangent w, smul_smul, smul_smul]
  have ne : v 0 ≠ 0 := vel_ne w
  congr 1
  change 2 = 2 * v 0 / _ * _ * _
  rw [div_mul_cancel₀ _ w.speed.ne', mul_inv_cancel_right₀ ne]

/-- Jacobian divergence in the slice convention. -/
private lemma det_pd :
    pd 0 d.det q = d.det q * (d.speed q * Wave.divSpace
      (Wave.phaseVel (L).prin d.phase) p) :=
  let hv := Wave.phaseVel_diff (h.diff k f) h.phase (h.nez k f)
  Wave.divSpace_clock h.emb h.jac (h.speed.differentiableAt (by decide))
    h.ok.speed.ne' hv.1 hv.2 (h.integrate k f)

/-- Scalar-corrected generator. Convert between transport in
half-density convention per cylinder time (`Wave.gen`) and transport as
in WKB per clock time (`gen`). -/
private lemma gen_id :
    d.gen k f g q =
      d.speed q • Wave.gen L p ξ -
        (pd 0 d.det q / (2 * d.det q)) • (1 : Matrix _ _ ℝ) := by
  have good : ((L).prin p).Good := by
    rw [corr]
    exact h.ok.temporal.wpOf_good
  have eik := (h.wave_eik k f).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_const] at eik
  have i := Wave.wkb_identity (h.diff k f) good h.phase eik (h.nez k f)
  simp only [h.cov, pd_phase _ (h.back.differentiableAt (by decide))] at i
  let a := ((L).prin p).ell.mv ξ 0
  have rat : (d.bulk g q)⁻¹ * a = d.speed q / 2 := by
    rw [inv_mul_eq_div, div_eq_div_iff (bulk_negative h.ok).ne (by norm_num)]
    have bulk : d.bulk g q = 2 * a / d.speed q := by simp only [a, corr]; rfl
    rw [bulk, mul_div_cancel₀ _ h.ok.speed.ne']
    ring
  dsimp only [gen]
  rw [show ((L) p).p = (L).prin p from rfl]
  rw [← neg_sub, i, smul_neg, smul_smul, rat, smul_sub, smul_smul,
    smul_smul, neg_sub, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    h.det_pd k f]
  congr 2
  field_simp [h.pos.ne']

end Perfect

/-! ## Wave transport along ducts -/

/-- Ray between clock readings, with perfect endpoints. -/
structure Window (d : Duct) (s : Frozen) (g : TenF) (u v : ℝ) (x : X 3) : Prop where
  left : Perfect d g (X.cons u x)
  right : Perfect d g (X.cons v x)
  ray : Ray.Segment (tensor g) (d.cyl (X.cons u x)) (d.cyl (X.cons v x))
    (d.pose (d.emb (X.cons u x))) {p | Weather s p}

namespace Window

variable {d : Duct} {s : Frozen} {g : TenF} {u v : ℝ} {x : X 3}
  (h : Window d s g u v x)
local notation "Q" => (X.cons u x)
local notation "R" => (X.cons v x)
local notation "Z" => (d.pose (d.emb Q))
local notation "U" => (d.cyl Q)
local notation "V" => (d.cyl R)

private lemma event (q : X 4) :
    Ray.event (d.cyl q) (d.pose (d.emb q)) = d.emb q :=
  X.cons_tail _

include h

lemma flow :
    Ray.flow (tensor g) 0 U V Z = d.pose (d.emb R) :=
  (h.left.ok.ray h.right.ok (by simp)).2

private lemma R_deriv (k : Shape) :
    HasDerivAt (fun t => Action.R k s g U t Z)
      (Wave.gen (k.wave s g) (d.emb R) (d.cov (d.emb R)) *
        Action.R k s g U V Z) V := by
  let l : Action.Leg := ⟨g, s, U, Z⟩
  have de := (l.calm h.ray (fun _ hp => hp.1)).d_disp k
  have x' : l.x V = d.emb R := by
    change Ray.event _ (Ray.flow (tensor g) 0 U V Z) = _
    rw [h.flow, event]
  have ξ' : l.ξ V = d.cov (d.emb R) := by
    change Ray.momentum _ _ _ (Ray.flow (tensor g) 0 U V Z) = _
    rw [h.flow, ← h.right.ok.cov]
  rwa [Action.Leg.gen, x', ξ'] at de

lemma cyl_deriv :
    HasDerivAt (fun b => d.cyl (X.cons b x)) (d.speed R) v :=
  hasDerivAt_pi.mp ((h.right.emb.differentiableAt (by decide)).along_time) 0

omit h in
private lemma rootDeriv {A : ℝ} (ha : 0 < A) {r : ℝ → ℝ} {w : ℝ}
    (hr : HasDerivAt r w v) (hp : 0 < r v) :
    HasDerivAt (fun b => Real.sqrt (A / r b))
      (-(w / (2 * r v)) * Real.sqrt (A / r v)) v := by
  convert ((hasDerivAt_const v A).div hr hp.ne').sqrt (div_pos ha hp).ne' using 1
  dsimp only [Pi.div_apply]
  have sq := Real.sq_sqrt (div_pos ha hp).le
  have : 0 < Real.sqrt (A / r v) := Real.sqrt_pos.2 (div_pos ha hp)
  generalize Real.sqrt (A / r v) = z at *
  field_simp
  field_simp at sq
  linear_combination -w * sq

/-- Exact propagator equation per clock; the divergence accounts for the Jacobian. -/
lemma prop_deriv (k : Shape) :
    HasDerivAt (fun b => d.prop k s g u b x)
      (d.gen k s g R * d.prop k s g u v x) v := by
  have ht := rootDeriv h.left.pos h.right.det.along_time h.right.pos
  have hr := (h.R_deriv k).scomp (h := fun t => d.cyl (X.cons t x)) v h.cyl_deriv
  unfold prop
  rw [h.right.gen_id]
  apply (ht.smul hr).congr_deriv
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm,
    neg_mul, neg_smul, smul_smul, smul_smul, smul_smul]
  rw [mul_comm (d.speed R)]
  abel

omit h in
private lemma calm : COn 0 s.a {p | Weather s p} :=
  fun _ hx => hx.1

private lemma law : Action.ScaleLaw s g (fun t => -t) U V Z := by
  apply Action.scaleLaw_comp (φ := fun y => -y 0) h.ray
  · intro p _
    exact ((contDiff_apply ℝ ℝ 0).neg).contDiffAt
  · intro p hp
    rw [hp.2]
    funext i
    simp only [grad4, Pi.neg_apply, pd_neg]
    rw [pd_apply (f := fun y => y) i differentiableAt_id, pd_id]
    simp [dtCov, Pi.single_apply, eq_comm]

lemma gain_split :
    d.gain g u v x = Real.sqrt (d.det Q / d.det R) * Action.gain g (fun t => -t) U V Z := by
  simp only [gain, Action.gain, flux, h.flow, Action.rayFlux, Action.momentum, event,
    ← h.left.ok.cov, ← h.right.ok.cov]
  rw [mul_div_mul_comm, Real.sqrt_mul (div_nonneg h.left.pos.le h.right.pos.le),
    show -U - -V = V - U by ring]
  ring

/-- Flag laws for the duct propagators. -/
lemma flag :
    Action.Flag (g (d.emb Q)) (g (d.emb R)) (d.cov (d.emb Q)) (d.cov (d.emb R))
      (d.parallel g u v x) (d.gain g u v x)
      (d.prop .red s g u v x) (d.prop .c s g u v x) (d.prop .x s g u v x) := by
  have base := Action.flag h.ray calm h.law
  simp only [h.flow, event, Action.momentum, ← h.left.ok.cov, ← h.right.ok.cov,
    h.left.ok.transport h.right.ok (by simp)] at base
  rw [h.gain_split]
  exact base.scale _

end Window

lemma Perfect.cone {d : Duct} {g : TenF} {q : X 4} (h : Perfect d g q) :
    Action.Cone (g (d.emb q)) (d.cov (d.emb q)) := by
  rw [Action.cone_iff']
  refine ⟨h.ok.temporal, h.ok.eik, fun e => h.ok.future.ne' ?_⟩
  rw [k, e, Mat.mv_zero]
  rfl

section
variable {d : Duct} {s : Frozen} {g : TenF} {u v : ℝ} {x : X 3} {q : X 4}

lemma Perfect.flux (h : Perfect d g q) : 0 < d.flux g q :=
  mul_pos h.pos (Action.flux_pos h.cone)

lemma Perfect.prop_self (h : Perfect d g (X.cons u x)) (k : Shape) :
    d.prop k s g u u x = 1 := by
  rw [prop]
  simp [Action.R, Wave.transport_self, div_self h.pos.ne']

lemma Perfect.gain_self (h : Perfect d g (X.cons u x)) :
    d.gain g u u x = 1 := by
  simp [gain, div_self h.flux.ne']

lemma Window.gain_pos (h : Window d s g u v x) : 0 < d.gain g u v x :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (div_pos h.left.flux h.right.flux))

end

/-! ## The two auxiliary systems after stripping gain -/

abbrev Side := Action.Lyapunov.Side

namespace Side
open scoped ER.Tensor

open ER.Raw

variable (j : Side)

/-- Pure auxiliary drift depending on local data; first derivatives only via tension `w`. -/
def vector (g u : Ten ℝ) (a : Aux ℝ) (w ξ v : X 4) : X 4 :=
  match j with
  | .c => cDrift g u a w ξ v
  | .x => xDrift u a w ξ v

def matrix (g u : Ten ℝ) (a : Aux ℝ) (w ξ : X 4) : Action.M4 :=
  Matrix.of fun i k => j.vector g u a w ξ (Pi.single k 1) i

lemma drift_expand (g u : Ten ℝ) (a : Aux ℝ) (w ξ v : X 4) (s : ℝ) :
    j.matrix g u a w (s • ξ) *ᵥ v = s • j.vector g u a w ξ v := by
  cases j <;> ein_tensor [matrix, vector, Matrix.mulVec, Matrix.of_apply, Pi.single_apply,
    dotProduct, xDrift_eq, cDrift_eq, mv, bil, Parallel.act, Parallel.dual, Parallel.along]

def cov (d : Duct) (g : TenF) (q : X 4) : X 4 :=
  (d.k (tensor g) (d.emb q) 0)⁻¹ • d.cov (d.emb q)

variable (d : Duct) (s : Frozen) (g : TenF)

/-- The bounded generator per cylinder time. -/
def M (q : X 4) : Action.M4 :=
  let p := d.emb q
  j.matrix (g p) (invTen (g p)) (s.a p) (s.C g p) (cov d g q)

/-- Clock generator after stripping gain. -/
def G (q : X 4) : Action.M4 := d.speed q • j.M d s g q

/-- Gain-stripped auxiliary propagator. -/
def P (u v : ℝ) (x : X 3) : Action.M4 :=
  (d.gain g u v x)⁻¹ •
    match j with
    | .c => d.prop .c s g u v x
    | .x => d.prop .x s g u v x

private def R (u v : ℝ) (z : Ray.Phase 3) (w : X 4) : X 4 :=
  (Action.gain g (fun t => -t) u v z)⁻¹ •
    match j with
    | .c => Action.R .c s g u v z *ᵥ w
    | .x => Action.R .x s g u v z *ᵥ w

variable {d s g} {u v : ℝ} {x : X 3}
local notation "Q" b:max => (X.cons b x)
local notation "Z" => (d.pose (d.emb (Q u)))
local notation "T" b:max => (d.cyl (Q b))

lemma self (h : Perfect d g (Q u)) : j.P d s g u u x = 1 := by
  cases j <;> simp [P, h.gain_self, h.prop_self]

private lemma P_eq (h : Window d s g u v x) (w : X 4) :
    j.P d s g u v x *ᵥ w = j.R s g (T u) (T v) Z w := by
  have pos := Real.sqrt_pos.mpr (div_pos h.left.pos h.right.pos)
  cases j <;>
    simp only [P, R, prop, h.gain_split, Matrix.smul_mulVec, mul_inv_rev, smul_smul,
      inv_mul_cancel_right₀ pos.ne']

private lemma R_deriv (h : Window d s g u v x)
    (w : X 4) {r : ℝ} (hr : r ∈ uIcc (T u) (T v)) :
    let y := Ray.flow (tensor g) 0 (T u) r Z
    let p := Ray.event r y
    let ξ := Ray.momentum (tensor g) 0 r y
    let A := invTen (g p)
    let F := fun t => j.R s g (T u) t Z w
    HasDerivWithinAt F ((mv A ξ 0)⁻¹ •
      j.vector (g p) A (s.a p) (s.C g p) ξ (F r)) (uIcc (T u) (T v)) r := by
  cases j
  · exact Action.gain_R_c h.ray Window.calm h.law w hr
  · exact Action.gain_R_x h.ray Window.calm h.law w hr

lemma mv_eq (q : X 4) :
    mv (invTen (g q)) (d.cov q) = d.k (tensor g) q := by
  change Mat.mv (unpack _) _ = _
  rw [invTen_unpack]
  rfl

/-- The gain-stripped equation. Read in cylinder time using
`P_eq`, the ray law (`R_deriv`), and the clock conversion. -/
lemma deriv (h : ∀ t ∈ uIcc u v, Window d s g u t x)
    (hm : MapsTo (fun t => T t) (uIcc u v) (uIcc (T u) (T v)))
    (r : ℝ) (hr : r ∈ uIcc u v) (w : X 4) :
    HasDerivWithinAt (fun t => j.P d s g u t x *ᵥ w)
      (j.G d s g (Q r) *ᵥ (j.P d s g u r x *ᵥ w)) (uIcc u v) r := by
  have win := h r hr
  have hz := j.R_deriv (h v right_mem_uIcc) w (show T r ∈ _ from hm hr)
  dsimp only at hz
  rw [win.flow, Window.event, ← win.right.ok.cov, mv_eq] at hz
  rw [P_eq j win, G, Matrix.smul_mulVec, M, cov, drift_expand]
  have hf := hz.scomp (h := fun t => T t) r win.cyl_deriv.hasDerivWithinAt hm
  exact hf.congr (fun t ht => P_eq j (h t ht) w) (P_eq j win w)

/-- Forward decay in cylinder distance. -/
lemma drop (h : Window d s g u v x) (hle : T u ≤ T v) {n : Action.NormsF}
    (hD : Ray.Segment (tensor g) (T u) (T v) Z
      {p | Weather s p ∧ s.Damped g n p ∧ CAt 1 n p})
    (w : X 4) :
    quad (j.norm (n (d.emb (Q v)))) (j.P d s g u v x *ᵥ w) ≤
      Real.exp (-100 * (T v - T u)) ^ 2 * quad (j.norm (n (d.emb (Q u)))) w := by
  have hd := Action.drops hD (fun _ hp => Window.calm _ hp.1) h.law hle
    (fun _ hp => hp.2.2) (fun _ hp => Action.decay_of_strict hp.2.1)
  simp only [h.flow, Window.event] at hd
  have hd' := (hd.scale (Real.sqrt (d.det (Q u) / d.det (Q v)))).scale
    (d.gain g u v x)⁻¹
  rw [← mul_assoc (Real.sqrt _), ← h.gain_split, inv_mul_cancel_left₀ h.gain_pos.ne'] at hd'
  cases j
  · exact hd'.le_c w
  · exact hd'.le_x w

end Side

/-! ## Single-point cap estimates -/

open scoped EstAuto

section Symbols
open scoped ER.PolyEst
variable {G : Gauge} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

lemma matrix_sym {α β : Type} [Fintype α] [Fintype β] {f : ℋ (E → Matrix α β ℝ)}
    (h : ∀ i j, G.Sym ⊤ (fun y => f y i j) x c s) :
    G.Sym ⊤ f x c s := by
  change G.Sym ⊤ (fun y i j => f y i j) x c s
  exact .pi (fun i => .pi (fun j => h i j))

lemma entry {α β : Type} [Fintype α] [Fintype β] {f : ℋ (E → Matrix α β ℝ)}
    (h : G.Sym ⊤ f x c s) (i : α) (j : β) :
    G.Sym ⊤ (fun y => f y i j) x c s := by
  change G.Sym ⊤ (fun y i j => f y i j) x c s at h
  exact (h.apply i).apply j

lemma ten_sym {f : ℋ (E → Ten ℝ)}
    (h : G.Sym ⊤ (fun y => unpack (f y)) x c s) :
    G.Sym ⊤ f x c s := by
  apply Gauge.Sym.pi
  intro i
  induction i using Sym2.inductionOn
  rename_i i j
  exact (h.apply i).apply j

variable {g u : ℋ (E → Ten ℝ)} {p : ℋ (E → Four (Ten ℝ))} {a : ℋ (E → Aux ℝ)}
    (hg : G.Sym ⊤ g x c 1) (hu : G.Sym ⊤ u x c 1)
    (hp : G.Sym ⊤ p x c s) (ha : G.Sym ⊤ a x c s)
include hg hu ha

section
include hp

lemma raw_C : G.Sym ⊤ (fun y => Raw.C (g y) (u y) (p y) (a y)) x c s := by
  polyest [hg, hu, hp, ha]

lemma raw_first (k : Shape) (v : Four (k.Idx → ℝ)) (j : k.Idx) :
    G.Sym ⊤ (fun y => rawFirst k (g y) (u y) (p y) (a y) v j) x c s := by
  cases k <;> dsimp only [rawFirst] <;> polyest [hg, hu, hp, ha]

end

omit ha

lemma Side.matrix_bound (j : Side) {w ξ : ℋ (E → X 4)} (ha : G.Sym ⊤ a x c 1)
    (hw : G.Sym ⊤ w x c 1) (hξ : G.Sym ⊤ ξ x c 1) :
    G.Sym ⊤ (fun y => j.matrix (g y) (u y) (a y) (w y) (ξ y)) x c 1 := by
  apply matrix_sym
  intro i k
  cases j <;> dsimp only [Side.matrix, Matrix.of_apply, Side.vector] <;>
    polyest [hg, hu, ha, hw, hξ]

end Symbols

section Aperture
variable [Epoch] {d : ℋ Duct} {s : ℋ Frozen} {g : ℋ TenF} {q : ℋ (X 4)}
variable (h : Delivery d s g)

section
variable {t y : ℝ} (H : Sound d (tensor g) q t y)
include H
omit [Epoch]

lemma det_mag' : K.Mag 0 (d.det q) := by
  dsimp only [det]
  dominance only [H.det_emb, H.speed]

lemma det_sym' : K.g.Sym ⊤ d.det q (cap t y) 1 := by
  unfold det
  simp_rw [← Real.sqrt_sq_eq_abs]
  est [H.jac_emb, H.speed_sym, H.speed, H.det_emb]
  all_goals dominance only [H.speed, H.det_emb]

lemma g_sym : K.g.Sym ⊤ (fun r => g (d.emb r)) q (cap t y) 1 :=
  ten_sym H.metric

lemma u_sym : K.g.Sym ⊤ (fun r => invTen (g (d.emb r))) q (cap t y) 1 := by
  apply ten_sym
  simp_rw [invTen_unpack]
  exact H.metric_inv

lemma det_tensor : K.Mag 0 ((tensor g (d.emb q)).det) := by
  have p := H.metric.det.val
  have n := H.metric_inv.det.val
  simp only [Function.comp_apply, Mat.det_inv] at *
  have ne : Ev ((tensor g (d.emb q)).det ≠ 0) :=
    H.works.mono fun w => w.temporal.lorentz.det
  dominance

lemma time_metric : K.Mag 0 ((tensor g (d.emb q)).inv 0 0) := by
  have p : K.g.Dom ((tensor g (d.emb q)).inv 0 0) 1 := ((H.metric_inv.apply 0).apply 0).val
  have n : K.Bd 0 (tensor g (d.emb q)).lapse := by
    have size := H.temporal
    have pos : Ev (0 < (tensor g (d.emb q)).lapse) := H.works.mono fun w => w.temporal.lapse_pos
    dsimp only [temporalSize] at size
    vdom [size, pos]
  have neg : Ev ((tensor g (d.emb q)).inv 0 0 < 0) :=
    H.works.mono fun w => w.temporal.inv_zero_neg
  change K.Bd 0 (Real.sqrt (-(tensor g (d.emb q)).inv 0 0))⁻¹ at n
  have hp : Ev (0 < -(tensor g (d.emb q)).inv 0 0) := neg.mono fun e => neg_pos.mpr e
  dominance! only [p, n, hp]

lemma bulk_mag' : K.Mag 0 (d.bulk g q) := by
  dominance only [H.works.mono fun w => bulk_eq w, H.k, H.speed, time_metric H]

omit H in
private lemma flux_eq :
    Ev (∀ r, d.flux g r =
      d.det r * (Real.sqrt |(tensor g (d.emb r)).det| * |d.k (tensor g) (d.emb r) 0|)) := by
  evt []
  intro r
  rw [flux, Action.flux, Side.mv_eq]
  rfl

lemma flux_mag' : K.Mag 0 (d.flux g q) := by
  dominance only [(flux_eq (d := d) (g := g)).mono fun e => e q, det_mag' H, det_tensor H, H.k]

lemma flux_sym' : K.g.Sym ⊤ (d.flux g) q (cap t y) 1 := by
  refine Gauge.Sym.congr ?_ (flux_eq.mono fun e => Eventually.of_forall e)
  simp_rw [← Real.sqrt_sq_eq_abs]
  have hm := H.metric
  have hk := H.k_pull
  dsimp only [Function.comp_def] at hm hk
  est [det_sym' H, det_tensor H, H.k] <;> dominance only [det_tensor H, H.k]

end

include h

lemma weather (hq : Here d q) : Ev (Weather s (d.emb q)) :=
  ((h.smooth hq).1.uc 0 le_top).and (h.scale hq)

lemma perfect (hq : Here d q) : Ev (Perfect d g q) := by
  have H := h.clear.sound hq
  have ne : Ev ((jac d.emb q).det ≠ 0) := by dominance only [H.det_emb]
  evt [h.clear.works hq, H.emb 2 le_top, H.back 2 le_top, ne, H.speed_sym.uc 1 le_top,
    (det_sym' H).uc 1 le_top, H.phase_drift.uc 2 le_top]
    with hw he hb hn hs hd hp
  exact ⟨hw, he, hb, hn, hs, hd.differentiableAt (by decide), hp⟩

section

variable (hq : Here d q) {t y : ℝ} (H : Sound d (tensor g) q t y)
include hq H

lemma bulk_sym' : K.g.Sym ⊤ (d.bulk g) q (cap t y) 1 := by
  refine Gauge.Sym.congr ?_ ((h.clear.works hq).mono fun hw => hw.mono fun _ w => bulk_eq w)
  have hk := H.k_pull
  dsimp only [Function.comp_def] at hk
  est [H.metric_inv, time_metric H, H.speed_sym, H.speed]
    <;> dominance only [time_metric H, H.speed]

lemma ell_sym :
    K.g.Sym ⊤ (fun r => (wp (g (d.emb r))).ell) q (cap t y) 1 := by
  refine Gauge.Sym.congr ?_ ((h.clear.works hq).mono fun hw => hw.mono fun _ w => wp_ell w)
  est [H.metric_inv, time_metric H]
  dominance only [time_metric H]

omit h hq [Epoch] in
lemma norm_sym :
    K.g.Sym ⊤ (fun r => normalizer (g (d.emb r))) q (cap t y) 1 := by
  simp only [normalizer, invTen_unpack]
  change K.g.Sym ⊤ (fun r => ((tensor g (d.emb r)).inv 0 0)⁻¹) q (cap t y) 1
  est [H.metric_inv, time_metric H]
  dominance only [time_metric H]

variable (hy : 0.81 * a ≤ y) (ht : y ≤ t)
include hy ht

lemma aux_sym' : K.g.Sym ⊤ (fun r => s.a (d.emb r)) q (cap t y) 1 := by
  est [(h.smooth hq).1, H.emb_drift ht]

lemma f_sym' : K.g.Sym ⊤ (fun r => s.f (d.emb r)) q (cap t y) 1 := by
  est [(h.smooth hq).2, H.emb_drift ht]

omit h hq H hy ht in
lemma apos : 0 < a := Epoch.tiny_pos _

lemma aux_hi : K.g.Sym ⊤ (fun r => s.a (d.emb r)) q (cap t y) (K.val ^ t) :=
  (h.aux_sym' hq H hy ht).mono (by dominance [apos])

omit h hq [Epoch] hy in
lemma grad : K.g.Sym ⊤ (fun r => grad4 g (d.emb r)) q (cap t y) (K.val ^ t) := by
  apply Gauge.Sym.pi
  intro i
  simpa only [one_mul] using! H.pd_pull ht (g_sym H) i

lemma C_high : K.g.Sym ⊤ (fun r => s.C g (d.emb r)) q (cap t y) (K.val ^ t) :=
  raw_C (g_sym H) (u_sym H) (grad H ht) (h.aux_hi hq H hy ht)

lemma b_sym (k : Shape) (i : Fin 4) :
    K.g.Sym ⊤ (fun r => (k.wave s g (d.emb r)).b i) q (cap t y) (K.val ^ t) := by
  apply matrix_sym
  intro j l
  simp_rw [b_eq]
  have hx := raw_first (g_sym H) (u_sym H) (grad H ht)
    (h.aux_hi hq H hy ht) k
  est [norm_sym H]

omit hy in
lemma Hess_sym (i j : Fin 4) :
    K.g.Sym ⊤ (fun r => pds [i, j] d.phase (d.emb r)) q (cap t y) (K.val ^ t) := by
  have pc : K.g.Sym ⊤ (pd j d.phase ∘ d.emb) q (cap t y) 1 :=
    (H.cov_pull.apply j).congr <| hq.onnhds h.clear.pos
      fun r hr => (h.clear.sound hr).pd_phase.mono fun e => e.self_of_nhds j
  exact (H.pd_pull ht pc i).mono (by dominance)

/-- Generator symbol bound at any available cap. Size can cost `K^t`
(first derivatives). -/
lemma gen_sym' (k : Shape) : K.g.Sym ⊤ (d.gen k s g) q (cap t y) (K.val ^ t) := by
  unfold gen
  simp only [prin]
  have hc := H.cov_pull
  dsimp only [Function.comp_def] at hc
  est [bulk_mag' H, h.bulk_sym' hq H, h.ell_sym hq H, h.Hess_sym hq H ht,
    h.b_sym hq H hy ht k]
  dominance only [bulk_mag' H]

end

lemma gen_uc (hq : Here d q) (k : Shape) : UCAt ⊤ (d.gen k s g) q :=
  (h.gen_sym' hq ((h.clear.sound hq).cost (le_max_left _ _) (le_max_left _ _))
    (le_max_right ..) le_rfl k).uc

/-! ## Clear-aperture calculus -/

variable {u v w : ℋ ℝ} {x : ℋ (X 3)}
    (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
include hu hv

omit h [Epoch] in
lemma between (hw : Ev (w ∈ uIcc u v)) : Here d (X.cons w x) := by
  constructor
  · have a := hu.time
    have b := hv.time
    simp only [over, X.cons_zero] at *
    have hw' : Ev (min u v ≤ w ∧ w ≤ max u v) := hw
    vdom [a, b, hw']
  · simpa only [X.tail_cons] using hu.labels

lemma gap : K.Bd 0 (v - u) := by
  have a := hu.time
  have b := hv.time
  simp only [over, X.cons_zero] at a b
  vdom [a, b, h.length, h.radius]

lemma window : Ev (Window d s g u v x) := by
  let D : ℋ (Set (X 4)) := {p | Weather s p}
  have seg := h.clear.segment (U := D) hu hv (by evt []; simp) fun _ => h.weather
  evt [h.perfect hu, h.perfect hv, seg] with l r seg'
  exact ⟨l, r, seg'⟩

lemma maps :
    Ev (MapsTo (fun t => d.cyl (X.cons t x)) (uIcc u v)
      (uIcc (d.cyl (X.cons u x)) (d.cyl (X.cons v x)))) := by
  apply Ev.forall_iff.mpr
  intro t
  apply Ev.imp_iff.mpr
  intro ht
  have hr := between hu hv ht
  evt [ht, h.clear.mono hu hr, h.clear.mono hr hu, h.clear.mono hv hr, h.clear.mono hr hv]
    with ht' h₁ h₂ h₃ h₄
  simpa only [uIcc, mem_Icc, min_le_iff, le_max_iff, h₁, h₂, h₃, h₄] using ht'

end Aperture

/-! ## Cap plumbing (cf. Pipe) -/

abbrev Triple := ℝ × ℝ × X 3
abbrev τ [Cur] (t : ℝ) : Unit → ℝ := fun _ => K.val ^ t
abbrev ρ [Cur] (y : ℝ) : Fin 3 → ℝ := fun _ => K.val ^ y
abbrev cost [Cur] (t y : ℝ) := Sum.elim (τ t) (ρ y)
abbrev cap3 [Cur] (t₁ t₂ y : ℝ) := Sum.elim (τ t₁) (cost t₂ y)

lemma rates_eq [Cur] (t₁ t₂ y : ℝ) : rates t₁ t₂ y = cap3 t₁ t₂ y := by
  funext i
  rcases i with i | i | i <;> rfl

section
variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

lemma port (p : ℋ P) (c : ℋ (ι → ℝ)) : K.g.Fits ⊤ (fun q => q) p c c :=
  Gauge.Fits.id

lemma route {p : ℋ P} {c : ℋ (ι → ℝ)}
    {u : ℋ (P → ℝ)} {x : ℋ (P → X 3)} {t y : ℝ}
    (hu : K.g.Fits ⊤ u p c (τ t)) (hx : K.g.Fits ⊤ x p c (ρ y)) :
    K.g.Fits ⊤ (fun q => X.cons (u q) (x q)) p c (cap t y) :=
  .xcons hu hx

end

/-! ## Flux gain -/

lemma exp_mag {r : ℋ ℝ} (p : ℝ) (hr : ¬ K.Lo 0 r) : K.Mag 0 (Real.exp (p * r)) := by
  have e : Ev (-1 ≤ p*r ∧ p*r ≤ 1) := by vdom [hr]
  have ee : Ev (Real.exp (-1) ≤ Real.exp (p * r) ∧ Real.exp (p * r) ≤ Real.exp 1) :=
    e.mono fun he => ⟨Real.exp_le_exp.mpr he.1, Real.exp_le_exp.mpr he.2⟩
  vdom [ee, Real.exp_pos (-1)]

section
variable {d : ℋ Duct} {g : ℋ TenF} {u v : ℋ ℝ} {x : ℋ (X 3)}
    {t₁ t₂ y : ℝ}
    (hu : Sound d (tensor g) (X.cons u x) t₁ y)
    (hv : Sound d (tensor g) (X.cons v x) t₂ y)
include hu hv

lemma cyl_mag (p : ℝ) :
    K.Mag 0 (Real.exp (p * (d.cyl (X.cons v x) - d.cyl (X.cons u x))) *
      Real.exp (p * (u - v))) := by
  simp_rw [← Real.exp_add, ← mul_add]
  apply exp_mag
  have a := hu.clock
  have b := hv.clock
  simp only [X.cons_zero] at a b
  vdom [a, b]

lemma cyl_one : K.Mag 0
    (Real.exp (d.cyl (X.cons v x) - d.cyl (X.cons u x)) * Real.exp (u - v)) := by
  simpa only [one_mul] using cyl_mag hu hv 1

variable [Epoch] {s : ℋ Frozen} (h : Delivery d s g)
    (hu' : Here d (X.cons u x)) (hv' : Here d (X.cons v x))
include h hu' hv'

lemma gain_mag' : K.Mag 0 (d.gain g u v x * Real.exp (u - v)) := by
  have u_pos := (h.perfect hu').mono fun w => w.flux
  have v_pos := (h.perfect hv').mono fun w => w.flux
  dsimp only [gain]
  dominance only [cyl_one hu hv, flux_mag' hu, flux_mag' hv, u_pos, v_pos]

lemma gain_sym' (hy : 0 ≤ y) (h₁ : y ≤ t₁) (h₂ : y ≤ t₂) :
    K.g.Sym ⊤ (fun p => d.gain g p.1 p.2.1 p.2.2)
      (u, v, x) (cap3 t₁ t₂ y) (Real.exp (v - u)) := by
  have Z := port (u, v, x) (cap3 t₁ t₂ y)
  have U := route Z.fst Z.snd.snd
  have V := route Z.snd.fst Z.snd.snd
  have cd : K.g.Drift ⊤ (fun p => d.cyl (X.cons p.2.1 p.2.2) - d.cyl (X.cons p.1 p.2.2))
      (u, v, x) (cap3 t₁ t₂ y) 1 :=
    ((V.postDrift ((hv.emb_drift h₂).apply 0)).sub
      (U.postDrift ((hu.emb_drift h₁).apply 0))).mono (by dominance)
  have inv : Ev (Real.exp (v - u) * Real.exp (u - v) = 1) := by
    evt []
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have ed := cd.exp (s := Real.exp (v-u)) (by dsimp only; dominance only [inv, cyl_one hu hv])
  dsimp only [gain]
  have u_pos := (h.perfect hu').mono fun w => w.flux
  have v_pos := (h.perfect hv').mono fun w => w.flux
  est [U.postSym (flux_sym' hu), V.postSym (flux_sym' hv)] <;>
    dsimp only <;> dominance only [flux_mag' hu, flux_mag' hv, u_pos, v_pos]

end

/-! ## Estimates for the auxiliary generator -/

/-- Long propagation hypotheses, in particular global aperture bounds at good costs. -/
structure Wide [Epoch] (d : ℋ Duct) (s : ℋ Frozen) (g : ℋ TenF)
    (t y : ℝ) : Prop extends Delivery d s g where
  hy : 0.81 * a ≤ y
  ht : y ≤ t
  radius_lo : K.Lo (-y) d.radius
  good : Clear d (tensor g) t y

variable [Epoch] {d : ℋ Duct} {s : ℋ Frozen} {g : ℋ TenF}
    {t y : ℝ} {q : ℋ (X 4)}

namespace Wide

variable (H : Wide d s g t y)
include H

lemma ypos : 0 < y := (mul_pos (by norm_num) apos).trans_le H.hy
lemma tpos : 0 < t := H.ypos.trans_le H.ht

variable (hq : Here d q)
include hq

lemma sound : Sound d (tensor g) q t y := H.good.sound hq

/-- Tension. Rough bound (`C_high`) through derivatives, then
renew at full strength (radius hypothesis gives a box). -/
lemma C_sym : K.g.Sym ⊤ (fun r => s.C g (d.emb r)) q (cap t y) 1 := by
  have step (p : ℋ (X 4)) (hp : K.g.Box (cap t y) (p-q) 1) : Here d p := by
    refine hq.add (Gauge.Dom.of_coord fun i => ?_)
    have hi := hp i
    dsimp only [cap] at hi
    by_cases h : i = 0
    · rw [ite_eq_left h] at hi; dominance! only [hi, H.ht, H.radius_lo]
    · rw [ite_eq_right h] at hi; dominance! only [hi, H.ht, H.radius_lo]
  refine Gauge.renew_box ?_ ⟨t, ?_⟩ ?_
  · intro i; dsimp only [cap]; dominance
  · intro p hp
    simp only [one_mul]
    exact H.C_high (step p hp) (H.sound (step p hp)) H.hy H.ht
  · intro p hp
    exact ((H.bounded (step p hp)).clm (.snd ℝ _ _)).of_ordinary

lemma cov_sym :
    K.g.Sym ⊤ (Side.cov d g) q (cap t y) 1 := by
  have h := H.sound hq
  have hk := h.k_pull
  have hc := h.cov_pull
  dsimp only [Function.comp_def] at hk hc
  unfold Side.cov
  est [h.k]
  · exact h.works.mono fun w => w.future.ne'
  · change K.g.Dom (1 : ℋ ℝ) ‖d.k (tensor g) (d.emb q) 0‖
    dominance only [h.k]

/-- Thus the cylinder generator has all-symbol bound. -/
lemma M_sym (j : Side) :
    K.g.Sym ⊤ (j.M d s g) q (cap t y) 1 := by
  have h := H.sound hq
  exact Side.matrix_bound (g_sym h) (u_sym h) j
    (H.aux_sym' hq h H.hy H.ht) (H.C_sym hq) (H.cov_sym hq)

lemma G_sym (j : Side) :
    K.g.Sym ⊤ (j.G d s g) q (cap t y) 1 := by
  unfold Side.G
  est [H.M_sym hq j, (H.sound hq).speed_sym]

end Wide

variable (h : Delivery d s g)
include h

section
variable (hq : Here d q)
include hq

lemma ord : ordinary.Dom (tensor g (d.emb q)) 1 ∧
    ordinary.Dom (tensor g (d.emb q)).inv 1 ∧
    ordinary.Dom (temporalSize (tensor g (d.emb q))) 1 := by
  obtain ⟨n, hn⟩ := h.damping
  have b : ordinary.Dom
      (temporalSize (tensor g (d.emb q)) + ‖n (d.emb q)‖ +
        ‖invTen (n (d.emb q)).1‖ + ‖invTen (n (d.emb q)).2‖) 1 := (hn _ hq).2
  have pos : Ev (0 < (tensor g (d.emb q)).lapse) :=
    (h.perfect hq).mono fun hp => hp.ok.temporal.lapse_pos
  dsimp only [temporalSize] at b ⊢
  refine ⟨?_, ?_, ?_⟩
  · vdom [b, pos]
  · change ordinary.Dom (Mat.inv (d := 3+1) (tensor g (d.emb q))) 1
    vdom [b, pos]
  · vdom [b, pos]

omit h hq [Epoch] in
lemma ord_le {F : Type} [NormedAddCommGroup F] {z : ℋ F}
    (hz : ordinary.Dom z 1) : ∃ B : ℝ, Ev (‖z‖ ≤ B) := by
  obtain ⟨B, hB⟩ := hz
  exact ⟨B, by simpa using hB⟩

lemma k_ord :
    ordinary.Dom (d.k (tensor g) (d.emb q)) (d.k (tensor g) (d.emb q) 0) := by
  obtain ⟨B, e⟩ := ord_le (h.ord hq).2.2
  obtain ⟨C, _, hc⟩ := temporal_norm_le 3 B
  refine ⟨C, ?_⟩
  evt [e, h.perfect hq] with he hp
  have ll := Damping.light hp.ok.temporal hp.cone.null (by rw [Side.mv_eq]; exact hp.ok.future)
  rw [Side.mv_eq] at ll
  rw [abs_of_pos hp.ok.future]
  exact hc _ hp.ok.temporal ((le_abs_self _).trans he) _ ll.future

lemma cov_ord : ordinary.Dom (Side.cov d g q) 1 := by
  have eq : Ev (Side.cov d g q =
      (tensor g (d.emb q)).mv
        ((d.k (tensor g) (d.emb q) 0)⁻¹ • d.k (tensor g) (d.emb q))) := by
    evt [h.perfect hq] with hp
    simp only [Side.cov, k, Mat.mv_smul, ← Mat.mm_mv,
      Mat.mm_inv hp.ok.temporal.lorentz.det, Mat.one_mv]
  apply Gauge.Dom.congr _ (eq.mono fun e => e.symm)
  have vk : ordinary.Dom ((d.k (tensor g) (d.emb q) 0)⁻¹ • d.k (tensor g) (d.emb q)) 1 := by
    dominance only [h.k_ord hq]
  exact ((Gauge.Sym.const (x := q) (k := ⊤) (c := 1) (m := ⊤) (h.ord hq).1).mv
    (.const vk)).val.trans (by dominance)

/-- Uniform ordinary bound on auxiliary cylinder generator values.
Supports bounded-length backwards estimates. -/
lemma M_ord (j : Side) : ordinary.Dom (j.M d s g q) 1 := by
  have hg : ordinary.Sym ⊤ (fun _ => g (d.emb q)) q 1 1 :=
    ten_sym (.const (h.ord hq).1)
  have hu : ordinary.Sym ⊤ (fun _ => invTen (g (d.emb q))) q 1 1 := by
    apply ten_sym
    simp_rw [invTen_unpack]
    exact .const (h.ord hq).2.1
  exact (Side.matrix_bound hg hu j (.const ((h.bounded hq).clm (.fst ℝ _ _)))
    (.const ((h.bounded hq).clm (.snd ℝ _ _))) (.const (h.cov_ord hq))).val

end

/-! ### Forward damping -/

section
open ER.Raw

variable {n : ℋ Action.NormsF}

private lemma norm_bounds (hq : Here d q)
    (hn : Ev (s.Damped g n (d.emb q) ∧ CAt 1 n (d.emb q)) ∧
      ordinary.Dom (Action.conditioning (g (d.emb q)) (n (d.emb q))) 1)
    (j : Side) :
    Ev (Mat.PosDef (unpack (j.norm (n (d.emb q))))) ∧
    K.g.Dom (j.norm (n (d.emb q))) 1 ∧ K.g.Dom (invTen (j.norm (n (d.emb q)))) 1 := by
  constructor
  · evt [hn.1] with hx
    have hp := (Action.decay_of_strict hx.1).pos
    cases j
    · exact hp.2
    · exact hp.1
  have b := hn.2
  change ordinary.Dom (temporalSize (tensor g (d.emb q)) + ‖n (d.emb q)‖ +
    ‖invTen (n (d.emb q)).1‖ + ‖invTen (n (d.emb q)).2‖) 1 at b
  have hz := (h.ord hq).2.2
  have b' : ordinary.Dom (n (d.emb q)) 1 := by vdom [b, hz]
  refine ⟨(b'.clm j.norm).of_ordinary, ?_⟩
  cases j
  · change K.g.Dom (invTen (n (d.emb q)).2) 1
    vdom [b, hz]
  · change K.g.Dom (invTen (n (d.emb q)).1) 1
    vdom [b, hz]

/-- Gain-stripped auxiliary decay, forward, as a matrix bound.
First apply `Side.drop` to the Lyapunov norms, then use conditioning. -/
lemma forward {u v : ℋ ℝ} {x : ℋ (X 3)} (hu : Here d (X.cons u x)) (hv : Here d (X.cons v x))
    (le : Ev (u ≤ v)) (j : Side) :
    K.g.Dom (j.P d s g u v x)
      (Real.exp (-100 * (d.cyl (X.cons v x) - d.cyl (X.cons u x)))) := by
  obtain ⟨n, hn⟩ := h.damping
  refine Gauge.Dom.pi fun i => Gauge.Dom.pi fun l => ?_
  obtain ⟨hp, _, hi⟩ := h.norm_bounds hv (hn _ hv) j
  have hm := (h.norm_bounds hu (hn _ hu) j).2.1
  let D : ℋ (Set (X 4)) := {p | Weather s p ∧ s.Damped g n p ∧ CAt 1 n p}
  have seg := h.clear.segment (U := D) hu hv (by evt []; simp)
    (fun _ hq => (h.weather hq).and (hn _ hq).1)
  let M : ℋ (Ten ℝ) := j.norm (n (d.emb (X.cons u x)))
  let N : ℋ (Ten ℝ) := j.norm (n (d.emb (X.cons v x)))
  have e : Ev (2 * |j.P d s g u v x i l| ≤
      Real.exp (-100 * (d.cyl (X.cons v x) - d.cyl (X.cons u x))) *
      (M s(l, l) + invTen N s(i, i))) := by
    evt [hp, h.window hu hv, h.clear.mono hu hv, le, seg] with hp' hw mono le' seg'
    exact Action.drop_entry hp' _ _ _ (Real.exp_pos _) (j.drop hw (mono.mpr le') seg')
  have a : K.g.Dom (M s(l, l)) 1 := Gauge.Dom.clm hm (.proj s(l, l))
  have b : K.g.Dom (invTen N s(i, i)) 1 := Gauge.Dom.clm hi (.proj s(i, i))
  vdom [a, b, e]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.Delivery
