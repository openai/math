module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightHalf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Exponential damping on the actual rays

The torus wave operator has estimated half-order transport along its positive-branch
bicharacteristics, in the disk. There it is the chamber-by-chamber canonical operator,
with metric conformal to the chamber metric. Hence these estimates apply to the
generator formed using the geometric phase covector along our rays. This works for
both signs; no time reversal is needed.

We also control this propagator for short backwards jumps. And we pass to joint jets
using one-sided estimates, avoiding any bounds on the condition number. Finally we
control the full propagator by an integrating factor formed with the ray density.

We give both providers in Light.Half:
* `half`: the half-density propagator estimate in joint jets, etc.
* `heat`: applicability to playback.
  This includes the geometric alignment of rays and operators on each leg.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Heat

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open EAlg WJ Ultra Stab.Laser Stab.Laser.Ray _root_.Filter _root_.Set
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "tier" => Budget.level 1

/-! ## Setup -/

section
variable (s : Site) (b : Bool)

/-- Canonical operator on disk, extended. -/
def canon := Boiler.Pof b s.g s.T

/-- Minus the 00 component of the inverse metric. -/
def gauge (x : X) := - (s.way.met b x)⁻¹ 0 0

def wind (x : X) : X := (canon s b x).a *ᵥ s.way.k b x

lemma mint_lc {x} (hx : x ∈ Way.field) : s.mint.lc b x = canon s b x :=
  (Boiler.Pof_apply b _ _ ((show _ < _ from hx).le.trans (by norm_num))).symm

lemma halfRate_eq {s : Site} {b : Bool} {x} (hx : x ∈ Way.field) :
    s.halfRate b x = LC.rate (canon s b x).a (LC.divA (canon s b) x) (canon s b x).b (s.way.k b x) := by
  have h : (fun y => (s.mint.lc b y).a) =ᶠ[𝓝 x] fun y => (canon s b y).a :=
    (Way.isOpen_field.eventually_mem hx).mono fun _ hy => congrArg _ (mint_lc s b hy)
  simp only [Site.halfRate, mint_lc s b hx]
  unfold LC.divA pd
  rw [h.fderiv_eq]

/-- Within range of the geometric estimates away from vertices. -/
structure Stop (i : UnitID) (l : Label) (t : ℝ) : Prop where
  pass : s.way.Pass b i l t
  far : s.way.Far b i t
  age : i.age t ≤ 100 * s.H i

/-- Raw setting: geometry of the lanes, regularity of the equation. -/
structure Day : Prop where
  good : s.way.Good
  pan (b : Bool) : Boiler.Pan ∞ s.ticks b s.g s.T

/-- Plus asymptotics: lane prices in the subpower budget; equation
coefficients and the exponential damping estimate priced in tier
(= level 1 budget; stronger bounds). -/
structure Cold (w : Theater) : Prop where
  day : Ev (Day w.site)
  rig : Way.Rig w.site.way w.site.K w.site.H
  bill (b : Hy Bool) (x : Hy (V 4)) (k : ℕ) : jnorm k (canon w.site b) x ≲[tier] 1
  cold (b : Hy Bool) :
    ∃ C : Hy ℝ, C ≲[tier] 1 ∧ Ev (Boiler.Heat (canon w.site b) (-0.99) C)

namespace Day

variable {s b} (d : Day s) {x : V 4}
include d

/-! ## The conformal relation -/

lemma sliced (b : Bool) (hx : x ∈ Way.field) : Sliced (s.way.met b x) :=
  d.good.sliced b ((show _ < _ from hx).le.trans (by norm_num))

lemma gauge_pos (b : Bool) (hx : x ∈ Way.field) : 0 < gauge s b x :=
  neg_pos.mpr (d.sliced b hx).inv_neg

lemma cd (b : Bool) : ContDiff ℝ ∞ (canon s b) := (d.pan b).pde.cd

lemma sym (b : Bool) (x : X) : (canon s b x).a.IsSymm :=
  ((d.pan b).good x).1.isSymm

lemma a (b : Bool) (hx : x ∈ Way.field) :
    (canon s b x).a = (gauge s b x)⁻¹ • (s.way.met b x)⁻¹ := by
  rw [canon, Boiler.Pof_a, Boiler.aof_apply _ _ ((show _ < _ from hx).le.trans (by norm_num))]
  change Reduced.psym (Reduced.encode (s.way.met b x)) = _
  rw [Reduced.psym_decode, Reduced.decode_encode_sliced (d.sliced b hx)]
  rfl

lemma conformal (b : Bool) (x) (hx : x ∈ Way.field) :
    LC.met (canon s b) x = gauge s b x • s.way.met b x := by
  refine Matrix.inv_eq_left_inv ?_
  rw [d.a b hx, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ (d.gauge_pos b hx).ne', one_smul]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d.sliced b hx).det_ne)

lemma regular (b : Bool) (x) (hx : x ∈ Way.field) :
    Bichar.Regular (LC.met (canon s b)) x := by
  constructor
  · exact (((d.cd b).of_le (by decide)).contDiffAt.fst.matrix_inv ((d.pan b).good x).1.det_ne)
  · filter_upwards [Way.isOpen_field.mem_nhds hx] with y hy
    rw [d.conformal b _ hy]
    exact (d.sliced b hy).smul (d.gauge_pos b hy)

open Stab.Port

variable {i : UnitID} {l : Label} {t r : ℝ}

lemma through (hr : s.way.Pass b i l r) (ht : s.way.Pass b i l t) :
    Bichar.Through (LC.met (canon s b)) Way.field r (s.way.sky b i l r).phase t ∧
    Sky.ofPhase t (Bichar.ray (LC.met (canon s b)) r (s.way.sky b i l r).phase t) =
        s.way.sky b i l t := by
  obtain ⟨h, e⟩ := (d.good.through hr.has hr.small hr.after ht.after).conformal Way.isOpen_field
    (d.regular b) (fun x hx => ⟨_, d.gauge_pos b hx, d.conformal b x hx⟩)
  refine ⟨h, ?_⟩
  rw [e, d.good.follows hr.has hr.small hr.after ht.after, Sky.atTime, Way.sky_t]

lemma fiber (hr : s.way.Pass b i l r) (ht : s.way.Pass b i l t) :
    s.halfRate b (s.way.place b i l t) = LC.fiberRate (canon s b) t
      (Bichar.ray (LC.met (canon s b)) r (s.way.sky b i l r).phase t) := by
  have eq := (d.through hr ht).2
  have hx := d.good.lanes_field _ ht.on.lanes
  rw [halfRate_eq hx]
  unfold LC.fiberRate Bichar.cov
  have e := congrArg Prod.fst eq
  have e' := congrArg Prod.snd eq
  simp only [Sky.ofPhase] at e e'
  rw [e, e', d.good.k_sky ht.on, rate_scale,
      Sky.cov, Way.place_time, Way.sky_place, d.conformal b _ hx, Bichar.wav_scale (d.gauge_pos b hx)]
  unfold Way.orientation
  split <;> norm_num

lemma transport {v C : ℝ} (h : Boiler.Heat (canon s b) v C) (hrt : r ≤ t)
    (hp : ∀ u ∈ uIcc r t, s.way.Pass b i l u)
    (hc : ContinuousOn (fun u => s.halfRate b (s.way.place b i l u)) (uIcc r t)) :
    ‖s.halfU b i l r t‖ ≤ C * Real.exp (v * (t - r)) := by
  let e := (s.way.sky b i l r).phase
  have hr := hp _ left_mem_uIcc
  have eq : s.halfU b i l r t = LC.transportHalf (canon s b) r e t :=
    Micro.ampAlong_congr isPreconnected_uIcc hc (fun _ hu => d.fiber hr (hp _ hu))
      left_mem_uIcc right_mem_uIcc
  rw [eq]
  refine h r t e hrt ((d.through hr (hp _ right_mem_uIcc)).1.mono ?_)
  exact fun x hx => (show rad (sp x) < 0.138 from hx).le

lemma push (b : Bool) (hx : x ∈ Way.field) :
    (canon s b x).a *ᵥ s.way.k b x = - (gauge s b x)⁻¹ • s.way.nullVec b x := by
  rw [d.a b hx, Matrix.smul_mulVec, Way.nullVec, smul_neg, neg_smul, neg_neg]

lemma speed (hx : x ∈ s.way.lanes b) :
    wind s b x 0 = -(gauge s b x)⁻¹ * s.way.nullVec b x 0 :=
  congrFun (d.push b (d.good.lanes_field b hx)) 0

lemma drift (hx : x ∈ s.way.lanes b) :
    s.way.velocity b x = (wind s b x 0)⁻¹ • wind s b x := by
  have f := d.good.lanes_field b hx
  have h := neg_ne_zero.mpr (inv_ne_zero (d.gauge_pos b f).ne')
  rw [d.speed hx, wind, d.push b f, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ h, mul_one, Way.velocity]

lemma wind_ne (hx : x ∈ s.way.lanes b) : wind s b x 0 ≠ 0 := by
  rw [d.speed hx]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero
    (d.gauge_pos b (d.good.lanes_field b hx)).ne')) (d.good.null_ne hx)

/-! ## Controlling the generator

One can normalize k at a point, using the metric applied to the velocity.
Ratios in the rate stay under control even when the raw k magnitude or its
inverse incurs costs only acceptable to the subpower budget. -/

lemma renorm (hx : x ∈ s.way.lanes b) :
    s.way.k b x =
      wind s b x 0 • gauge s b x • (s.way.met b x *ᵥ s.way.velocity b x) := by
  have f := d.good.lanes_field b hx
  rw [smul_comm, d.drift hx, Matrix.mulVec_smul, smul_inv_smul₀ (d.wind_ne hx),
    wind, d.a b f, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_inv_smul₀ (d.gauge_pos b f).ne', mv_inv (d.sliced b f).det_ne]

lemma speed_null (hx : x ∈ s.way.lanes b) :
    bil (s.way.met b x) (s.way.velocity b x) (s.way.velocity b x) = 0 := by
  have hdet := (d.sliced b (d.good.lanes_field b hx)).det_ne
  rw [Way.velocity, bil_smul_smul, Way.nullVec, bil_neg_left, bil_neg_right, neg_neg,
    bil, mv_inv hdet, dotProduct_comm, ← bil, d.good.k_null hx, mul_zero]

end Day

/-! ## Change of normalization

Compared with the half-density generator, the full amplitude generator
also has a scalar ray-divergence term. The corresponding propagators differ by
a factor built from the flux: the vector `wind`, multiplied by `mass`, is
(minus) the divergence-free ray current. We use this to **estimate** the full
propagator — naïvely integrating the full rates in a bound on the norm could
give an exponential with very bad cost. -/

def mass (x : X) :=
  Real.exp (2 * x 0) * s.way.vol b x * s.way.flux b x * gauge s b x

def breath (x : X) := dilation (canon s b x) (jCov (s.way.proper b) x) (LC.divA (canon s b) x)

def full (x : X) := (canon s b x).phaseRate (jCov (s.way.proper b) x)

namespace Day

variable {s b} (d : Day s) {x : V 4}
include d

lemma split (hx : x ∈ s.way.lanes b) :
    full s b x = s.halfRate b x + breath s b x • 1 := by
  rw [halfRate_eq (d.good.lanes_field _ hx)]
  exact phase_dilation _ (d.sym ..) _ _

lemma pos (hx : x ∈ s.way.lanes b) : 0 < mass s b x := by
  have f := d.good.lanes_field b hx
  exact mul_pos (mul_pos (mul_pos (Real.exp_pos _)
    (Real.sqrt_pos.mpr (abs_pos.mpr (d.sliced b f).det_ne))) (d.good.flux_pos hx)) (d.gauge_pos b f)

lemma balance (hx : x ∈ s.way.lanes b) :
    mass s b • wind s b =ᶠ[𝓝 x] -s.way.current b := by
  filter_upwards [(d.good.lanes_open b).mem_nhds hx] with y hy
  have f := d.good.lanes_field b hy
  change mass s b y • wind s b y = _
  rw [wind, d.push b f, mass, smul_smul, mul_neg, mul_assoc,
    mul_inv_cancel₀ (d.gauge_pos b f).ne', mul_one, neg_smul]
  rfl

lemma conserved (hx : x ∈ s.way.lanes b) :
    divergence (mass s b • wind s b) x = 0 := by
  rw [divergence, ← neg_zero, ← d.good.current_div hx, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have p : pd j (mass s b • wind s b) x = pd j (-s.way.current b) x :=
    congrFun (grad_congr (d.balance hx)) j
  rw [p, pd_neg, Pi.neg_apply]

/-- If the generator along the segment is the full one. -/
theorem full_factor {A : ℝ → Matrix SymIx SymIx ℝ}
    {r t} {i} {l} (hp : ∀ u ∈ uIcc r t, s.way.Pass b i l u)
    (eq : ∀ u ∈ uIcc r t, A u = full s b (s.way.place b i l u))
    (hA : ContinuousOn A (uIcc r t))
    (hg : ContinuousOn (fun u => s.halfRate b (s.way.place b i l u)) (uIcc r t))
    (hm : ∀ u ∈ uIcc r t, DifferentiableAt ℝ (mass s b) (s.way.place b i l u)) :
    Micro.ampAlong A r t =
      (√(mass s b (s.way.place b i l t)) / √(mass s b (s.way.place b i l r))) • s.halfU b i l r t := by
  refine amp_density (d := fun u => mass s b (s.way.place b i l u))
    (q := fun u => breath s b (s.way.place b i l u)) isPreconnected_uIcc hA hg
    (fun u hu => (eq u hu).trans (d.split (hp u hu).on.lanes))
    (fun u hu => d.pos (hp u hu).on.lanes) ?_ left_mem_uIcc right_mem_uIcc
  intro u hu
  have hx := (hp u hu).on.lanes
  have hg := d.good.deriv_place (hp u hu).on
  rw [d.drift hx] at hg
  exact (dilation_deriv ((d.cd b).contDiffAt.fst.differentiableAt (by simp))
    ((d.good.k_cd hx).differentiableAt (by simp)) (hm u hu) hg (d.conserved hx)).hasDerivWithinAt

end Day

/-! ## Reading off the phase rate

When changing the normalization of a phase, `tc` scales with it, the
phase rate does not change, and velocity is indeed ray velocity. -/

variable {s b}

theorem Day.phase (d : Day s) {x} (hx : x ∈ s.way.lanes b)
    {a : ℝ} (ha : a ≠ 0) {ξ : Cov} (e : ξ = a • jCov (s.way.proper b) x) :
    (canon s b x).phaseRate ξ = full s b x ∧
    (canon s b x).tc ξ.1 = a * (-2 * wind s b x 0) ∧
    (canon s b x).tc ξ.1 ≠ 0 ∧
    (canon s b x).vel ξ.1 = s.way.velocity b x := by
  have n := d.wind_ne hx
  have k : ξ.1 = a • s.way.k b x := by rw [e]; rfl
  have tc : (canon s b x).tc ξ.1 = a * (-2 * wind s b x 0) := by
    rw [k, tc_scale, LC.tc, LC.vec_eq _ (d.sym ..)]
    rfl
  refine ⟨by rw [e, phase_scale _ _ ha, full], tc,
    tc.symm ▸ mul_ne_zero ha (mul_ne_zero (by norm_num) n), ?_⟩
  rw [k, vel_scale _ _ ha, d.drift hx, LC.vel, LC.tc, LC.vec_eq _ (d.sym ..),
    Pi.smul_apply, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ (by norm_num : (-2:ℝ) ≠ 0), mul_one]
  rfl

end

/-! ## Long propagation cost

Forward, or a jump of tier-bounded length. On sub-jumps of such jumps, an exponential
scale permits losses in its exponent (even backwards). -/

/-- Forward, or a short jump. -/
def Ok (r t : Hy ℝ) : Prop :=
  Ev ((r : ℝ) ≤ t) ∨ (t - r ≲[tier] 1)

lemma tier_exp (x : Hy ℝ) (h : x ≲[tier] 1) : Real.exp x ≲[tier] 1 := by
  simpa only [Real.exp_zero] using (exp_comparable (y := 0) (by simpa using h)).1

lemma Ok.sub {r t p q : Hy ℝ} (h : Ok r t)
    (hq : Ev (q ∈ uIcc r t)) (hp : Ev (p ∈ uIcc r q)) : Ok p q := by
  rcases h with h | h
  · left
    filter_upwards [h, hq, hp] with _ h hq hp
    rw [uIcc_of_le h] at hq
    rw [uIcc_of_le hq.1] at hp
    exact hp.2
  · refine .inr ((Budget.Bound.of_abs_le ?_).trans h)
    filter_upwards [hq, hp] with _ hq hp
    rw [← Real.dist_eq, ← Real.dist_eq, dist_comm t r]
    exact Real.dist_le_of_mem_uIcc hq (uIcc_subset_uIcc left_mem_uIcc hq hp)

lemma tier_exp_diff {r t : Hy ℝ} (h : t - r ≲[tier] 1) (a b : ℝ) :
    Real.exp (a * (t - r)) ≲[tier] Real.exp (b * (t - r)) := by
  exact (exp_comparable (by ugrow [h])).1

lemma Ok.exp {r t : Hy ℝ} (h : Ok r t) {a b : ℝ} (hab : a ≤ b) :
    Real.exp (a * (t - r)) ≲[tier] Real.exp (b * (t - r)) := by
  rcases h with h | h
  · exact .of_le (.of_forall (Real.exp_pos _).le)
      (h.mono fun h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr h)))
  · exact tier_exp_diff h _ _

variable {w : Theater}

local notation "S" => w.site
local notation "W" => w.site.way
local notation "subB" => w.scale.sub

/-! ## The half-density propagator -/

namespace Cold
open scoped Ultra.JGrow

variable (o : Cold w) {c : Hy Bool} {i : Hy UnitID} {l : Hy Label} {r t : Hy ℝ}
  {x : Hy (V 4)}
include o

lemma core (c : Hy Bool) (x : Hy (V 4)) : SmoothJetAt tier 1 (canon S c) x := by
  have cd : Ev (ContDiffAt ℝ ∞ (canon S c) x) :=
    o.day.mono fun d => (d.cd c).contDiffAt
  exact ⟨fun k => ⟨cd.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top), o.bill c x k⟩, fun _ => cd⟩

lemma lapse (hx : Ev (x ∈ Way.field)) (c : Hy Bool) :
    SmoothJetAt tier 1 (gauge S c) x := by
  unfold gauge
  jgrow [(o.rig.met_field hx c).inv]

/-! ## Cost of generator values; cost of generator jets -/

lemma speed (hx : Ev (x ∈ (W).lanes c)) : ‖(W).velocity c x‖ ≲[tier] 1 := by
  obtain ⟨K, Ks, Kc⟩ := o.rig.cabinet
  have z := Ks.map fun k (a : ℝ) => ∀ g ∈ k, ∀ v, bil g v v ≤ 0 → ‖v‖ ≤ a * |v 0|
  obtain ⟨C, Cs, bound⟩ := z.ev_exists.mp (Kc.mono fun hK => by
    obtain ⟨A, -, hA⟩ := exists_uniform_speed hK.1 (fun _ hg => hK.2.1 hg)
    exact ⟨A, fun _ hg => hA.filter_mono (nhds_le_nhdsSet hg) |>.self_of_nhds⟩)
  refine (tier).bound_one.mpr ⟨C, Cs, ?_⟩
  filter_upwards [o.day, hx, Kc, bound] with _ d hx hK k
  have v0 : (W).velocity c x 0 = 1 := inv_mul_cancel₀ (d.good.null_ne hx)
  simpa only [v0, abs_one, mul_one, abs_norm] using k _ (hK.2.2 c x
    ((show _ < _ from d.good.lanes_field _ hx).le.trans (by norm_num))) _ (d.speed_null hx).le

lemma gen_bound (hx : Ev (x ∈ (W).lanes c)) : ‖(S).halfRate c x‖ ≲[tier] 1 := by
  have f : Ev (x ∈ Way.field) := by
    filter_upwards [o.day, hx] with _ d hx using d.good.lanes_field _ hx
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (f.mono fun hf =>
      (congrArg norm (halfRate_eq hf)).le))
    (rate_bound (o.core c x).val (divA_jet (o.core c x)).val ?_ ?_)
  · filter_upwards [o.day, hx] with _ d hx using d.wind_ne hx
  · have h := (scale_jet (o.lapse f c)
      (mv_jet (o.rig.met_field f c).met (.const (o.speed hx)))).val
    have e : Ev (‖(W).k c x‖ =
        ‖wind S c x 0‖ * ‖gauge S c x • ((W).met c x *ᵥ (W).velocity c x)‖) := by
      filter_upwards [o.day, hx] with _ d hx
      rw [← norm_smul, ← d.renorm hx]
    change _ ≲[tier] wind S c x 0
    ugrow [e, h]

lemma ray (h : Ev (Stop S c i l t)) : Way.RayBill W subB c i l t :=
  o.rig.ray_pass (h.mono Stop.pass) (h.mono Stop.age)

lemma lane (h : Ev (Stop S c i l t)) :
    Way.LaneBill W subB c i ((W).place c i l t) :=
  o.rig.lane (l := l) (h.mono fun hi => hi.pass.on) (h.mono Stop.far) (h.mono Stop.age)

lemma field (h : Ev (Stop S c i l t)) :
    Ev ((W).place c i l t ∈ Way.field) := by
  filter_upwards [o.day, h] with _ d h using d.good.lanes_field _ h.pass.on.lanes

lemma map (h : Ev (Stop S c i l t)) :
    Slide subB (fun p : Label × ℝ => (W).place c i p.1 p.2) (l, t) := by
  simpa only [sub_add_cancel] using (Slide.of_jet (o.ray h).place).add
    (.const ((W).event i))

local notation "Y" => w.site.way.place c i l

lemma wind_size (hp : Ev (Stop S c i l t)) :
    wind S c (Y t) 0 ≐[subB] 1 := by
  refine Budget.SameOrder.trans (y := -(gauge S c (Y t))⁻¹ * (S).way.nullVec c (Y t) 0) ?_ ?_
  · refine .of_ev_eq ?_
    filter_upwards [hp, o.day] with _ h d using d.speed h.pass.on.lanes
  · unfold gauge
    ugrow [(o.lane hp).null_order, (o.rig.met_field (o.field hp) c).lapse, w.level_le_sub]

lemma half_jet (h : Ev (Stop S c i l t)) :
    SmoothJetAt subB 1 ((S).halfRate c) ((W).place c i l t) := by
  have a := (o.core c (Y t)).mono_budget w.level_le_sub
  apply (rate_jet a (o.lane h).k (divA_jet a) (o.wind_size h).2).congr
  filter_upwards [o.field h] with _ hf
  exact (Way.isOpen_field.eventually_mem hf).mono fun _ hy => halfRate_eq hy

lemma gen_jet (h : Ev (Stop S c i l t)) :
    SmoothJetAt subB 1
      (fun p : Label × ℝ => (S).halfRate c ((W).place c i p.1 p.2)) (l, t) :=
  (o.map h).pre (o.half_jet h)

/-! ## Propagator -/

lemma regular (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u)) :
    Ev (∀ u ∈ uIcc r t,
      ContDiffAt ℝ ∞ (fun p : Label × ℝ => (S).halfRate c ((W).place c i p.1 p.2)) (l, u)) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => (o.gen_jet ?_).sm
  filter_upwards [h, hu] with _ h hu using h u hu

lemma cd (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u)) :
    Ev (ContDiffAt ℝ ∞ (fun p : Label × ℝ × ℝ => (S).halfU c i p.1 p.2.1 p.2.2) (l, r, t)) := by
  filter_upwards [o.regular h] with _ hc
  refine Micro.contDiffAt_ampAlong (by simp) (by simp) contDiffAt_snd.fst contDiffAt_snd.snd ?_
  intro u hu
  exact (hc u hu).comp (f := fun p => (p.1.1, p.2)) ((l, r, t), u)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma along (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u)) :
    Ev (∀ u ∈ uIcc r t,
      ContDiffAt ℝ ∞ (fun u => (S).halfRate c ((W).place c i l u)) u) := by
  filter_upwards [o.regular h] with _ hc u hu
  exact (hc u hu).comp u (contDiffAt_const.prodMk contDiffAt_id)

lemma deriv (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u)) :
    Ev (HasDerivAt (fun v => (S).halfU c i l v t)
      (-((S).halfU c i l r t * (S).halfRate c ((W).place c i l r))) r) := by
  filter_upwards [o.along h] with _ hc
  let A := fun v => (S).halfRate c ((W).place c i l v)
  obtain ⟨a, b, hr, hA⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (((hc _ left_mem_uIcc).of_le (show 0 ≤ (∞) by simp)).eventually (by simp))
  have hI : IsPreconnected (Ioo a b ∪ uIcc r t) :=
    IsPreconnected.union r hr left_mem_uIcc isPreconnected_Ioo isPreconnected_uIcc
  refine (amp_start (A := A) hI ?_ (.inl hr) (.inr right_mem_uIcc)).hasDerivAt
    (mem_of_superset (isOpen_Ioo.mem_nhds hr) subset_union_left)
  rintro u (hu | hu)
  · exact (show ContDiffAt ℝ 0 A u from hA hu).continuousAt.continuousWithinAt
  · exact (hc u hu).continuousAt.continuousWithinAt

lemma decay (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u))
    (ok : Ok r t) :
    ‖(S).halfU c i l r t‖ ≲[tier] Real.exp (-0.99 * (t - r)) := by
  have hc : Ev (ContinuousOn (fun u => (S).halfRate c ((S).way.place c i l u)) (uIcc r t)) :=
    (o.along h).mono fun hc u hu => (hc u hu).continuousAt.continuousWithinAt
  rcases ok with k | k
  · obtain ⟨C, kC, hC⟩ := o.cold c
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (kC.mul_left .rfl)
    filter_upwards [h, hc, o.day, k, hC] with _ h hc d k hC
    exact d.transport hC k (fun u hu => (h u hu).pass) hc
  · have h' : ‖(S).halfU c i l r t‖ ≲[tier] 1 := by
      refine amp_crude tier_exp k hc fun u hu => o.gen_bound ?_
      filter_upwards [h, hu] with _ h hu
      exact (h u hu).pass.on.lanes
    exact h'.trans (by simpa only [zero_mul, Real.exp_zero] using tier_exp_diff k 0 _)

lemma length (hr : Ev (Stop S c i l r)) (ht : Ev (Stop S c i l t)) :
    t - r ≲[subB] 1 := by
  simpa only [UnitID.age, sub_sub_sub_cancel_right] using (o.ray ht).age.sub (o.ray hr).age

omit o in
/-- Reusable form of `amp_jet`. The condition P keeps us in scope. -/
theorem joint {A : Hy (Label → ℝ → Matrix SymIx SymIx ℝ)} (q : ℝ)
    (len : t - r ≲[subB] 1)
    {P : Hy (ℝ → Prop)} (h : Ev (∀ u ∈ uIcc r t, P u)) (ok : Ok r t)
    (hA : ∀ u : Hy ℝ, Ev (P u) →
      SmoothJetAt subB 1 (fun p : Label × ℝ => A p.1 p.2) (l, u))
    (val : ∀ v u : Hy ℝ, Ev (∀ z ∈ uIcc v u, P z) → Ok v u →
      ‖Micro.ampAlong (A l) v u‖ ≲[subB] Real.exp (q * (u - v))) :
    SmoothJetAt subB (Real.exp (q * (t - r)))
      (fun p : Label × ℝ × ℝ => Micro.ampAlong (A p.1) p.2.1 p.2.2) (l, r, t) := by
  refine amp_jet (x := (l, r, t)) (A := fun p => A p.1) (q := q)
    Slide.id.snd.fst Slide.id.snd.snd len ?_ ?_
  · intro u hu
    refine (Slide.id.fst.fst.pair Slide.id.snd).pre (x := ((l, r, t), u)) (hA u ?_)
    filter_upwards [h, hu] with _ h hu using h u hu
  · intro v u hu hv
    refine val v u ?_ (ok.sub hu hv)
    filter_upwards [h, hu, hv] with _ h hu hv z hz
    exact h z (uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hu hv) hu hz)

/-- Joint jets with the propagated exponential damping. -/
theorem jet (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u))
    (ok : Ok r t) :
    SmoothJetAt subB (Real.exp (-0.99 * (t - r)))
      (fun p : Label × ℝ × ℝ => (S).halfU c i p.1 p.2.1 p.2.2) (l, r, t) := by
  have len := o.length (h.mono fun h => h _ left_mem_uIcc) (h.mono fun h => h _ right_mem_uIcc)
  exact joint (A := fun l u => (S).halfRate c ((S).way.place c i l u)) (-0.99) len h ok
    (fun _ => o.gen_jet) (fun _ _ h k => (o.decay h k).mono w.level_le_sub)

/-! ## Full amplitude via density -/

lemma mass_diff (hp : Ev (Stop S c i l t)) :
    Ev (DifferentiableAt ℝ (mass S c) (Y t)) := by
  have f := o.field hp
  filter_upwards [hp, o.day, (o.lapse f c).sm, (o.rig.met_field f c).vol.sm]
    with _ h d hg hv
  exact ((((contDiffAt_const.mul (contDiffAt_apply ..)).exp.mul hv).mul
    (d.good.flux_cd h.pass.on.lanes)).mul hg).differentiableAt (by simp)

lemma mass_size (hp : Ev (Stop S c i l t)) :
    mass S c (Y t) ≐[subB] Real.exp (2 * Cyl.shift i.slot) := by
  have m := o.rig.met_field (o.field hp) c
  have e : ∀ t z : ℝ, Real.exp (2 * z) = Real.exp (2 * t) * Real.exp (-2 * (t - z)) :=
    fun _ _ => by rw [← Real.exp_add]; congr 1; ring
  simp only [mass, gauge, Way.place_time]
  refine Budget.SameOrder.trans (y := Real.exp (2 * t) * Real.exp (-2 * i.age t))
    ?_ (.of_ev_eq (.of_forall (e _ _).symm))
  have z := (o.lane hp).flux_order
  simp only [Way.place_time] at z
  ugrow [m.vol_order, m.lapse, w.level_le_sub, z]

lemma mass_ratio (hr : Ev (Stop S c i l r)) (ht : Ev (Stop S c i l t)) :
    √(mass S c (Y t)) / √(mass S c (Y r)) ≲[subB] 1 := by
  have k := (o.mass_size ht).trans (o.mass_size hr).symm
  have hp (u : Hy ℝ) (h : Ev (Stop S c i l u)) : Ev (0 < mass S c (Y u)) := by
    filter_upwards [o.day, h] with _ d h using d.pos h.pass.on.lanes
  ugrow [k, hp _ hr, hp _ ht]

/-- Decay for any matrix evolution agreeing with the full generator along
the ray segment. -/
lemma full_decay {A : Hy (ℝ → Matrix SymIx SymIx ℝ)}
    (h : Ev (∀ u ∈ uIcc r t, Stop S c i l u)) (ok : Ok r t)
    (eq : Ev (∀ u ∈ uIcc r t, A u = full S c (Y u)))
    (hA : Ev (ContinuousOn A (uIcc r t))) :
    ‖Micro.ampAlong A r t‖ ≲[subB] Real.exp (-0.99 * (t - r)) := by
  refine Budget.Bound.trans ?_ ((o.mass_ratio (h.mono fun h => h _ left_mem_uIcc)
      (h.mono fun h => h _ right_mem_uIcc)).abs.mul_left
    ((o.decay h ok).mono w.level_le_sub))
  have m : Ev (∀ u ∈ uIcc r t, DifferentiableAt ℝ (mass S c) (Y u)) := by
    refine ev_forall.mpr fun u => ev_imp.mpr fun hu => o.mass_diff ?_
    filter_upwards [h, hu] with _ h hu using h u hu
  refine (Budget.SameOrder.of_ev_eq ?_).1
  filter_upwards [h, o.day, eq, hA, m, o.along h] with _ h d eq hA m hc
  rw [d.full_factor (fun u hu => (h u hu).pass) eq hA
    (fun u hu => (hc u hu).continuousAt.continuousWithinAt) m, norm_smul, Real.norm_eq_abs]

end Cold

/-! ## Half-propagator contract -/

lemma fixed {α : Type} [Finite α] (a : Hy α) : ∃ z : α, Ev ((a : α) = z) :=
  std_zero_iff.mp ((Std.const univ).of_mem_finite (.of_forall (finite_univ)) (.of_forall (mem_univ _)))

theorem cold_start [Boiler.PlateAPI] [Boiler.SnowAPI] {w : Theater} (on : w.Online) : Cold w := by
  have p := Boiler.PlateAPI.pantry on.cert.toRawOK
  have snow := Boiler.SnowAPI.winter on.cert.toRawOK on.cert.stock
  refine ⟨?_, on.climate.rig, ?_, ?_⟩
  · filter_upwards [on.climate.rig.good, p.pan false, p.pan true] with _ g h j
    exact ⟨g, by rintro (_|_) <;> assumption⟩
  · intro c x k
    obtain ⟨z, e⟩ := fixed c
    refine .trans (.of_ev_eq ?_) ((p.base.pde z).jets k x)
    exact e.mono fun e => by rw [e]; rfl
  · intro c
    obtain ⟨z, e⟩ := fixed c
    obtain ⟨C, h, k⟩ := snow.base.heat z
    refine ⟨C, h.level_bound, ?_⟩
    filter_upwards [e, k] with _ e k
    rw [e]
    exact k.2

lemma nonneg (s : Site) (i : UnitID) : 0 ≤ s.H i :=
  mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))

lemma stops {s : Site} {b i l r t}
    (h : ∀ u ∈ uIcc r t, s.Corridor b i l u) : ∀ u ∈ uIcc r t, Stop s b i l u := by
  intro u hu
  obtain ⟨hp, ht, z⟩ := h u hu
  exact ⟨hp, fun e => le_trans (by norm_num [Way.L]) (z e).le,
    ht.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (nonneg ..))⟩

public theorem half [Boiler.PlateAPI] [Boiler.SnowAPI] : HalfAPI where
  ode on :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun h =>
        (cold_start on).deriv (h.mono stops)
  cd on :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
      ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun h =>
        (cold_start on).cd (h.mono stops)
  jet on le h := (cold_start on).jet (h.mono stops) (.inl le)

/-! ## Exterior raw alignment

On any clear leg the aperture phase agrees in this chamber with the proper
phase divided by ζ. This identifies the playback wave generator and the
ray derivative directions. Changing the frame by T gives exactly the
transport expression in Cartesian variables; for the phase voice we need
only the vector field relation. No asymptotic price here. -/

open Cyl

local notation "Cd" => ContDiffAt ℝ ∞

def τ (s : Site) (b : Bool) (x : X) :=
  (s.mint.lc b x).tc (grad (s.carrier ∘ putAt b) x)

/-- Extra raw geometry for playback on exterior legs. -/
structure Noon (s : Site) : Prop where
  day : Day s
  walk : Walk s
  focus : s.Focused
  domain : s.mint.Domain
  echo : s.mint.Echo s.ticks

namespace Noon

variable {s : Site} (n : Noon s) {p : Leg} {l : Label} {t : ℝ}
include n

local notation "y" => place s p l t
local notation "φ" => s.carrier ∘ putAt p.c
local notation "lc" => s.mint.lc p.c y

lemma here (h : Clear s p l t) : s.mint.Here p.c y :=
  ⟨n.domain, (show _ < _ from h.field).le.trans (by norm_num)⟩

lemma cov (h : Clear s p l t) :
    jCov (φ) y = (s.way.ζ p.i)⁻¹ • jCov (s.way.proper p.c) y := by
  rw [← jCov_smul]
  refine jCov_congr ((n.focus.carrier_eq h.field h.surround).trans ?_)
  filter_upwards [n.walk.near_on h.on] with z hz
  rw [Way.phase, n.walk.index_eq hz.1, div_eq_inv_mul]
  rfl

lemma velocity (h : Clear s p l t) :
    matrix s p.c y = full s p.c y ∧
    τ s p.c y = (s.way.ζ p.i)⁻¹ * (-2 * wind s p.c y 0) ∧
    τ s p.c y ≠ 0 ∧
    (lc).vel (grad (φ) y) = s.way.velocity p.c y := by
  rw [matrix, τ, mint_lc s _ h.field]
  exact n.day.phase h.on.lanes (inv_ne_zero (n.walk.ζ_pos h.has).ne') (n.cov h)

lemma place_rate (h : Clear s p l t) :
    HasDerivAt (place s p l) ((lc).vel (grad (φ) y)) t := by
  rw [(n.velocity h).2.2.2]
  exact n.walk.place_deriv h

variable [Bank.API]

lemma ray : RayAligned s where
  vel h := (n.velocity h).2.2.2.symm
  denom_ne h := mul_ne_zero (n.here h).laws.D_pos.ne' (n.velocity h).2.2.1

lemma det (h : Clear s p l t) (v : Voice) : (line s v p l t).F.det ≠ 0 := by
  cases v
  · simpa only [line, unit, Matrix.det_one] using one_ne_zero (α := ℝ)
  · exact (n.here h).laws.T_det

lemma vec (h : Clear s p l t) (k : X) :
    (s.mint.localOp p.c y).vec k = s.mint.D p.c y • (lc).vec k := by
  have e : (s.mint.localOp p.c y).a = s.mint.D p.c y • (lc).a := (n.here h).laws.a
  rw [LC.vec, LC.vec, e, Matrix.transpose_smul, ← smul_add, Matrix.smul_mulVec, smul_neg]

lemma signal (h : Clear s p l t) (v : Voice) {u : Fabric}
    (hu : Cd u (putAt p.c y)) :
    Signal (line s v p l) (trace s u p l) (test s v u (putAt p.c y)) t := by
  have laws := (n.here h).laws
  have hr := (n.here h).radius
  have hx : putAt p.c y ∈ s.exterior := h.cartesian
  have hp : Cd (φ) y := (n.focus.carrier_cd hx).comp _ (contDiff_putAt _).contDiffAt
  have hc := hu.comp _ (contDiff_putAt _).contDiffAt
  cases v with
  | wave =>
    rw [test, n.focus.transport_eqn hr hx hu, laws.transport hp hc, laws.via_eq]
    exact signal_transport (c := unit s .wave p.c) (ξ := jCov (φ) y)
      (n.velocity h).2.2.1 laws.D_pos.ne' (n.place_rate h)
      ((laws.T_cd.matrix_mulVec hc).differentiableAt (by simp)) laws.T_det rfl rfl
  | phase =>
    have e (j) := n.focus.D_eqn hr hx (p := fun x => u x j) (contDiffAt_pi.mp hu j)
    rw [test, funext e]
    refine signal_phase («y» := place s p l) (c := line s .phase p l)
      (w := (s.mint.localOp p.c y).vec (grad (φ) y)) ?_ (hc.differentiableAt (by simp)) (fun _ => rfl) rfl
    rw [n.vec h]
    change HasDerivAt _ (-(denom s p.c y)⁻¹ • -(_ • _)) t
    rw [denom, neg_smul_neg, mul_inv_rev, mul_smul, inv_smul_smul₀ laws.D_pos.ne']
    exact n.place_rate h

lemma play (h : Clear s p l t) (v : Voice) (u : Fabric) (hu : Cd u (cart s p l t)) (f) :
    Signal (line s v p l) (trace s u p l) f t ↔ test s v u (cart s p l t) = f := by
  refine ⟨fun k => (n.signal h v hu).get k (n.det h v) ?_, fun e => e ▸ n.signal h v hu⟩
  cases v
  · exact neg_ne_zero.mpr (inv_ne_zero (n.ray.denom_ne h))
  · exact inv_ne_zero (n.ray.denom_ne h)

/-! ## Echo of the wires -/

local notation "y'" => y + tx s.period 0

omit n [Bank.API] in
lemma cov_shift (f : X → ℝ) (x a : X) :
    jCov f (x + a) = jCov (fun z => f (z + a)) x := by
  have d (g : X → ℝ) (i) : pd i (fun z => g (z + a)) = fun z => pd i g (z + a) :=
    funext fun z => congrFun (grad_translate ..) i
  refine Prod.ext (grad_translate ..).symm (funext fun i => funext fun j => ?_)
  change pd i (pd j _) _ = pd i (pd j _) _
  rw [d, d]

omit [Bank.API] in
lemma cov_echo (h : Clear s p l t) : jCov (φ) (y') = jCov (φ) y := by
  rw [cov_shift]
  apply jCov_congr
  have hx : putAt p.c y ∈ s.surround := h.surround
  filter_upwards [(contDiff_putAt p.c).continuous.continuousAt.eventually
    (n.walk.surrounds.mem_nhds hx)] with z hz
  have hz' : putAt p.c z ∈ s.surround := hz
  simpa only [Function.comp_apply, Site.period, putAt_dy, one_mul] using
    n.focus.carrier_echo (k := 1) hz'.1

omit [Bank.API] in
lemma canon_echo (b : Bool) (x) :
    canon s b (x + tx s.period 0) = canon s b x := by
  rw [← tx_sp x, ← tx_add, add_zero]
  exact congrFun ((n.day.pan b).pde.time (x 0)) (sp x)

lemma echo_unit (h : Clear s p l t) (v : Voice) :
    unit s v p.c (y') = unit s v p.c y := by
  have h' := n.walk.next_clear h
  have field' : (y') ∈ Way.field := by rw [← n.walk.place_next h]; exact h'.field
  have here' : s.mint.Here p.c (y') :=
    ⟨n.domain, (show _ < _ from field').le.trans (by norm_num)⟩
  have l' : s.mint.lc p.c (y') = lc := by
    rw [mint_lc s _ field', mint_lc s _ h.field, n.canon_echo]
  have T : s.mint.T p.c (y') = s.mint.T p.c y := by
    rw [← here'.laws.link_zero, ← (n.here h).laws.link_zero, Site.period, n.echo.echoes.frame]
  have d : s.mint.D p.c (y') = s.mint.D p.c y := by
    rw [Bank.Mint.D, Bank.Mint.D, Site.period, n.echo.echoes.par]
  have g : grad (φ) (y') = grad (φ) y := congrArg Prod.fst (n.cov_echo h)
  cases v <;> simp only [unit, denom, matrix, T, d, l', g, n.cov_echo h]

lemma loops : Loops s := by
  apply n.walk.loops
  · intro x
    simpa only [one_mul] using (n.focus.dy_surround (k := 1) (x := x)).mp
  · intro _ _ _ h v
    rw [line, line, n.walk.place_next h]
    exact n.echo_unit h v

end Noon

/-! ## Costs on legs -/

structure LitPrep (w : Theater) : Prop where
  setting : Cold w
  safe : Bank.Safe w.site.mint w.site.ticks
  noon : Ev (Noon w.site)

namespace LitPrep

variable (o : LitPrep w) {p : Hy Leg} {l : Hy Label} {r t : Hy ℝ}
include o

local notation "y" => place S p l t

lemma stop (h : Ev (Clear S p l t)) : Ev (Stop S p.c p.i l t) := by
  filter_upwards [o.noon, h] with _ n h
  exact ⟨h.toPass, n.walk.far h.on h.ext,
    h.age.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (nonneg ..))⟩

lemma young (h : Ev (Clear S p l t)) : max (-p.i.age t) 0 ≲[tier] 1 := by
  have k := o.setting.rig.fare (h.mono fun h => h.has)
  refine .trans (.of_abs_le ?_) (k.start_age p.c (h.mono fun h => h.small))
  filter_upwards [h] with _ h
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le ((neg_le_neg (sub_le_sub_right h.after.le _)).trans (neg_le_abs _)) (abs_nonneg _)

lemma seam {i : Hy UnitID} (h : Ev ((S).has i)) (k : Hy Half) :
    i.age ((W).seam i k) ≲[tier] 1 := by
  have a : Ev (|k.sign * (2 * Way.L)| ≤ 0.6) :=
    .of_forall (by intro; rw [abs_mul, Half.abs_sign]; norm_num [Way.L])
  unfold Way.seam; ugrow [((o.setting.rig.fare h).stamp a).val]

lemma mouth (u : Optic.Cue) (h : Ev (Fits S p.i l)) :
    p.i.age (meet S u p l) ≲[tier] 1 ∧ Slide subB (meet S u p) l := by
  have k := o.setting.rig.fare (h.mono Fits.has)
  have r := h.mono Fits.small
  have b : Ev (Light.mouth u p.c ∈ Way.sleeve) := .of_forall (Walk.mouth_sleeve ..)
  have j := (k.reach p.c r b).mono_budget w.level_le_sub
  have a := Slide.of_jet ((Slide.id.pair (.const (Light.mouth u p.c))).pre (x := l) j)
  refine ⟨k.reach_age p.c r b, ?_⟩
  simpa only [UnitID.age, sub_add_cancel] using! a.add (.const (shift p.i.slot))

lemma τ_size (h : Ev (Clear S p l t)) : τ S p.c y ≐[subB] 1 := by
  have z := (o.setting.rig.fare (h.mono fun h => h.has)).ζ.mono w.level_le_sub
  refine Budget.SameOrder.trans
    («y» := ((W).ζ p.i)⁻¹ * (-2 * wind S p.c y 0)) ?_ ?_
  · refine .of_ev_eq ?_
    filter_upwards [o.noon, h] with _ n h using (n.velocity h).2.1
  · unfold place
    ugrow [o.setting.wind_size (o.stop h), z]

lemma cable (v : Voice) (h : Ev (Clear S p l t)) :
    Cable subB (unit S v p.c) y := by
  have q : Bank.Quote (S).mint p.c y := o.safe.chamber p.c (by
    filter_upwards [o.noon, h] with _ n h using (n.here h).radius)
  have c : SmoothJetAt subB 1 ((S).mint.lc p.c) y := by
    apply ((o.setting.core p.c y).mono_budget w.level_le_sub).congr
    exact h.mono fun h =>
      (Way.isOpen_field.eventually_mem h.field).mono fun _ hx => mint_lc _ _ hx
  have ph : SmoothJetAt subB 1 ((S).carrier ∘ putAt p.c) y := by
    apply (o.setting.lane (o.stop h)).phase.congr
    filter_upwards [o.noon, h] with _ n h using n.focus.carrier_eq h.field h.surround
  have a := jCov_jet ph
  have τinv : SmoothJetAt subB 1 (fun z => (τ S p.c z)⁻¹) y :=
    recip_jet (tc_jet c a.fst) (o.τ_size h).2
  have u : SmoothJetAt subB 1 (fun z => (denom S p.c z)⁻¹) y := by
    simp only [denom, mul_inv_rev]
    exact scale_jet τinv (q.Dinv.mono_budget w.level_le_sub)
  cases v with
  | wave =>
    exact ⟨phaseRate_jet c a (o.τ_size h).2, q.T.mono_budget w.level_le_sub,
      q.Tinv.mono_budget w.level_le_sub, u⟩
  | phase => exact ⟨const_jet 0, const_jet 1, const_jet (1⁻¹), u.neg⟩

lemma line_cable (v : Voice) (h : Ev (Clear S p l t)) :
    Cable subB (Function.uncurry (line S v p)) (l, t) :=
  (o.setting.map (o.stop h)).preCable (o.cable v h)

lemma net [Bank.API] (v : Voice) :
    Ev (∀ p l, Network (line S v p l) (road S p l)) := by
  refine ev_forall.mpr fun p => ev_forall.mpr fun l => ?_
  have k : Ev (∀ t, Clear S p l t →
      ContinuousAt (fun r => (line S v p l r).A) t ∧
      ContinuousAt (fun r => (line S v p l r).F) t ∧
      ContinuousAt (fun r => (line S v p l r).q) t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun h => ?_
    have c := ((Slide.const l).pair Slide.id).preCable (x := t) (o.line_cable v h)
    filter_upwards [c.A.sm, c.F.sm, c.q.sm] with _ a f q
    exact ⟨a.continuousAt, f.continuousAt, q.continuousAt⟩
  filter_upwards [o.noon, k] with _ n k
  obtain ⟨op, conn⟩ := n.walk.interval p l
  exact ⟨op, conn.isPreconnected, fun _ h => n.det h v,
    fun _ h => (k _ h).1.continuousWithinAt,
    fun _ h => (k _ h).2.1.continuousWithinAt,
    fun _ h => (k _ h).2.2.continuousWithinAt⟩

lemma aligned [Bank.API] : Ev (Aligned S) := by
  filter_upwards [o.noon, o.net .phase, o.net .wave] with _ n ph wa
  exact n.walk.aligned (by rintro (_|_) <;> assumption) (fun _ _ _ h => n.play h)

variable [Bank.API]

lemma decay (v : Voice) (h : Ev (uIcc r t ⊆ road S p l)) (k : Ok r t) :
    ‖Micro.ampAlong (fun u => (line S v p l u).A) r t‖ ≲[subB] v.cost (t - r) := by
  cases v with
  | phase =>
    have e (a b : ℝ) : Micro.ampAlong (ι := SymIx) (𝕜 := ℝ) (fun _ => 0) a b = 1 :=
      Micro.ampAlong_eq isPreconnected_univ continuousOn_const (g := fun _ => 1)
        (fun u _ => by rw [zero_mul]; exact hasDerivWithinAt_const ..)
        (mem_univ _) rfl (mem_univ _)
    simp only [Voice.cost, Voice.delta, neg_zero, zero_mul, Real.exp_zero, line, unit, e]
    exact .const _
  | wave =>
    have hp : Ev (∀ u ∈ uIcc r t, Stop S p.c p.i l u) := by
      refine ev_forall.mpr fun u => ev_imp.mpr fun hu => o.stop ?_
      filter_upwards [h, hu] with _ h hu using h hu
    refine (o.setting.full_decay hp k ?_ ?_).trans
      ((k.exp (by norm_num [Voice.delta])).mono w.level_le_sub)
    · filter_upwards [o.noon, h] with _ n h u hu using (n.velocity (h hu)).1
    · filter_upwards [o.net .wave, h] with _ N h using (N p l).contA.mono h

theorem lit : Lit w where
  aligned := o.aligned
  young := o.young
  time h := (o.setting.ray (o.stop h)).age
  seam := o.seam
  meet u _ _ := o.mouth u
  line v := o.line_cable v
  amp v {p l r t} hr ht short := by
    have h : Ev (uIcc r t ⊆ road S p l) := by
      filter_upwards [o.noon, hr, ht] with _ n hr ht using n.walk.seg hr ht
    have ok : Ok r t := by
      by_cases g : Ev ((r : ℝ) ≤ t)
      · exact .inl g
      refine .inr (.trans (.of_abs_le ?_) short)
      filter_upwards [ev_not.mpr g] with _ g
      rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge g)), abs_sub_comm]
    exact Cold.joint (-v.delta) (A := fun l u => (line S v p l u).A)
      (o.setting.length (o.stop hr) (o.stop ht))
      (P := Clear S p l) h ok (fun _ hu => (o.line_cable v hu).A) (fun _ _ => o.decay v)

end LitPrep

public theorem heat [Optic.FocusAPI] [Bank.API] [Bank.SafeAPI]
    [Boiler.PlateAPI] [Boiler.SnowAPI] : HeatAPI where
  lit {w} on walk := by
    have o : LitPrep w := by
      have safe : Bank.Safe w.site.mint w.site.ticks := Bank.SafeAPI.safe on.cert.toRawOK
      refine ⟨cold_start on, safe, ?_⟩
      filter_upwards [(cold_start on).day, walk, Optic.FocusAPI.focused on,
        safe.domain, safe.echo] with _ d g f D e using ⟨d, g, f, D, e⟩
    exact ⟨o.lit, o.noon.mono fun n => n.loops, o.noon.mono fun n => n.ray⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance]
  SmoothBranching.PRS.Control.Light.Heat.half
  SmoothBranching.PRS.Control.Light.Heat.heat

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Heat
