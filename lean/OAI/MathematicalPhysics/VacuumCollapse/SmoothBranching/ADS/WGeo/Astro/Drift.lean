module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroSteer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroSets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI

/-!
# Marked rays after the diagonal

Reflecting proof, ADS §§H, I, Y. At a single step of the exact radial
return dynamics we follow simple observables of momenta (direction,
log energy, a latitude weight). We track them in high jets. In
particular we estimate infinitesimal stretching with a precision on
the scale of the slow step.

This file:
* error of a step compared to the current
* error of a step's action on observables
* A frame with a precise growth bound on every segment. It uses
  a stretch of the meridian variable to cap the contribution to
  infinitesimal stretching from the bulge in meridian speed. It
  cheaply controls angular derivatives, without any angular chart
  restrictions, and is a function of ordinary phase-space variables.
* `Trial.rates`, the first part of the optical estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
@[expose] public section

open Filter Set
open scoped Real Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped Ultra.Auction Ultra.Grow Ultra.JGrow
open Ultra Years Ray
open Yard (time)
open scoped FastInstances FastInstances.Normed

/-! ## Costs and scales -/
section
variable [Request] [Design] [Scene]

/-- Polynomial in inverse d. -/
def fee : Budget where
  ok x := ∃ q : ℝ, Ev (|x| ≤ d ^ (-q))
  const a := ⟨1, by price []⟩
  down h := by rintro ⟨q, b⟩; exact ⟨q, by price [h, b]⟩
  mul := by rintro _ _ ⟨p, a⟩ ⟨q, b⟩; exact ⟨p+q, by price [a, b]⟩
  proper := by
    refine ⟨d^(Real.log d), ?_⟩
    rintro ⟨q, b⟩
    price [b]

lemma paid {x : Hy ℝ} (h : x ≲[fee] 1) : ∃ q : ℝ, Ev (|x| ≤ d ^ (-q)) :=
  fee.bound_one.mp h

@[scoped price_rule fee] lemma d_unit : d ≐[fee] 1 := by
  have a : fee.ok d⁻¹ := ⟨1, by price []⟩
  price [a]

@[scoped price_rule fee] lemma M_tiny [Sparse] : M ≺[fee] 1 := by
  rintro ⟨x, ⟨q, a⟩, _, b⟩
  price [a, b]

end

def tick [Tempo] : ℝ := π * sigma

section
variable [Request] [Design] [Scene] [Pace] [PaceOK]
lemma tick_size : tick ≐[fee] M ∧ Ev (0 < tick) := by
  unfold tick
  obtain ⟨q, a⟩ := PaceOK.speed
  price [a, Real.pi_pos]

end

lemma quad {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {f : Hy (E → F)} {x y : Hy E}
    (h : ∀ u : Hy E, Ev (u ∈ segment ℝ x y) → AllJetAt b 1 f u) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[b] ‖y-x‖ ^ 2 := by
  obtain ⟨_, _, _, a⟩ := jetAt_uniform b (fun u => u ∈ segment ℝ x y) (fun _ => 1) (fun _ => 1)
    (fun _ => f) id fun u hu => h u hu 1
  obtain ⟨c, bc, pos, z⟩ := jetAt_uniform b (fun u => u ∈ segment ℝ x y) (fun _ => 1) (fun _ => 1)
    (fun _ => fderiv ℝ f) id fun u hu => (h u hu).fderiv 1
  refine ⟨c, b.bound_one.mp bc, pos, ?_⟩
  filter_upwards [a, z, pos] with i A Z p
  simp only [id_eq, abs_one, mul_one] at Z
  rw [abs_norm, abs_of_nonneg (sq_nonneg _), pow_two, ← mul_assoc]
  have cv := convex_segment (𝕜:=ℝ) x y
  apply cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun u hu => (A u hu).1.differentiableAt (by simp)) _
    (left_mem_segment ..) (right_mem_segment ..)
  intro u hu
  exact (cv.norm_image_sub_le_of_norm_fderiv_le (fun u hu => (Z u hu).1.differentiableAt (by simp))
    (fun u hu => (fderiv_le_jnorm le_rfl).trans (Z u hu).2)
    (left_mem_segment ..) hu).trans (by gcongr; exact norm_sub_le_of_mem_segment hu)

/-! ## Shell and observables -/

def Shell (p : Hy (V 3)) := rad p ≐ 1

@[scoped price_rule rad] lemma euclid_norm {n} (p : V n) :
    ‖p‖ ≤ rad p ∧ rad p ≤ Real.sqrt n * ‖p‖ := ⟨norm_le_rad _, rad_le _⟩

lemma dot_bound (p q : Hy (V 3)) : Ev (|p ⬝ᵥ q| ≤ rad p * rad q) :=
  .of_forall (abs_dotProduct_le ..)

attribute [scoped price_def] Shell InBand

namespace Shell
variable {p q : Hy (V 3)}

lemma ne (hp : Shell p) : Ev (p ≠ 0) :=
  (show Ev (rad p ≠ 0) by aprice [hp]).mono (rad_eq_zero.not.mp ·)

lemma halo (hp : Shell p) {b : Budget} (h : ‖q - p‖ ≺[b] 1) : Shell q := by
  aprice [hp, h, Ev.of_forall (abs_rad_sub_rad_le q p)]

lemma range (hp : Shell p) : ∃ r R : ℝ, 0 < r ∧ Ev (r ≤ rad p ∧ rad p ≤ R) := by
  obtain ⟨⟨R, _, a⟩, ⟨c, p, b⟩⟩ := hp
  exact ⟨_, _, inv_pos.mpr p, show Ev (_ ∧ _ ≤ R) by aprice [a, b, p]⟩

lemma of_smooth (hp : Shell p) {b : Budget} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 3 → F}
    (h : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    AllJetAt b 1 f p := by
  obtain ⟨r, R, pos, a⟩ := hp.range
  exact .of_compact ((isCompact_rad_le R).inter_left (isClosed_le continuous_const continuous_rad))
    (fun x hx => h x (rad_pos_iff.mp (pos.trans_le hx.1))) a

end Shell

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An observable with polynomial (in inverse d) jet costs on compact annuli. -/
def Probe [Request] [Design] [Scene] (f : Hy (V 3 → F)) :=
  ∀ (p : Hy (V 3)), Shell p → AllJetAt fee 1 f p

section
variable [Request] [Design] [Scene] {f : Hy (V 3 → F)} {p q : Hy (V 3)}

lemma Probe.lin (h : Probe f) (hp : Shell p) (a : ‖q-p‖ ≺[fee] 1) :
    ‖f q - f p - fderiv ℝ f p (q-p)‖ ≲[fee] ‖q-p‖^2 :=
  quad fun _ hx => h _ (hp.halo ((Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (hx.mono norm_sub_le_of_mem_segment)).trans_strict a))

lemma Probe.lip (h : Probe f) (hp : Shell p) (hq : Shell q) :
    ‖f q - f p‖ ≲[fee] ‖q-p‖ := by
  by_cases a : 1 ≲[fee] ‖q-p‖
  · vgrow [(h _ hp).val, (h _ hq).val, a]
  · vgrow! [h.lin hp a, a, (h _ hp).fderiv.val]

end

/-! ## Velocity -/

def pole : V 3 := Pi.single 2 1
def lat (p : V 3) : ℝ := dir p 2
def e (p : V 3) : V 3 := pole - lat p • dir p
def spin : V 3 →L[ℝ] V 3 :=
  (show V 3 →ₗ[ℝ] V 3 from ⟨⟨cross3 pole, cross3_add pole⟩, fun _ _ => cross3_smul ..⟩).toContinuousLinearMap
def tangent (f : Current) (p : V 3) :=
  f.u (lat p) • e p + f.spin (lat p) • spin (dir p)
def drift (f : Current) (p : V 3) :=
  rad p • (f.r (lat p) • dir p + tangent f p)
def ln (p : V 3) := Real.log (rad p)

lemma lat_mem (p : V 3) : lat p ∈ strip := by
  refine abs_le.mp ((norm_le_pi_norm _ _).trans ((norm_le_rad _).trans ?_))
  by_cases h : p = 0
  · simp [h]
  rw [rad_dir h]

lemma smooth_lat {p : V 3} (hp : p ≠ 0) : ContDiffAt ℝ ∞ lat p :=
  (ContinuousLinearMap.proj 2).contDiff.comp_contDiffAt p (contDiffAt_dir hp)

lemma smooth_ln {p : V 3} (hp : p ≠ 0) : ContDiffAt ℝ ∞ ln p :=
  (contDiffAt_rad hp).log (rad_eq_zero.not.mpr hp)

lemma pole_dot (p : V 3) : pole ⬝ᵥ p = p 2 := by simp [pole]

lemma skew (p : V 3) : p ⬝ᵥ spin p = 0 := by
  change p ⬝ᵥ cross3 pole p = 0
  simp [dotProduct, Fin.sum_univ_three, cross3, arr3]
  ring

lemma spin_z (p : V 3) : spin p 2 = 0 := by
  change cross3 pole p 2 = 0
  simp [cross3, pole, arr3]

lemma f_lat {p : V 3} (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ lat p v = fderiv ℝ dir p v 2 :=
  DFunLike.congr_fun (((ContinuousLinearMap.proj 2 : V 3 →L[ℝ] ℝ).hasFDerivAt).comp p
    (differentiableAt_dir hp).hasFDerivAt).fderiv v

lemma lat_form {p : V 3} (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ lat p v = (rad p)⁻¹ * (e p ⬝ᵥ v) := by
  rw [f_lat hp, fderiv_dir hp, e, lat, sub_dotProduct, pole_dot, smul_dotProduct,
    smul_eq_mul, mul_comm (dir p 2)]
  rfl

lemma f_ln {p : V 3} (hp : p ≠ 0) (v : V 3) :
    fderiv ℝ ln p v = (rad p)⁻¹ * (dir p ⬝ᵥ v) := by
  rw [← fderiv_rad hp]
  exact DFunLike.congr_fun (((differentiableAt_rad hp).hasFDerivAt.log
    (rad_eq_zero.not.mpr hp))).fderiv v

lemma e_perp {p : V 3} (hp : p ≠ 0) : e p ⬝ᵥ dir p = 0 := by
  rw [e, sub_dotProduct, pole_dot, smul_dotProduct, rad_eq_one.mp (rad_dir hp)]
  simp [lat]

lemma drift_dot (f : Current) {p : V 3} (hp : p ≠ 0) :
    dir p ⬝ᵥ drift f p = rad p * f.r (lat p) := by
  have e0 := (dotProduct_comm ..).trans (e_perp hp)
  simp [drift, tangent, dotProduct_add, dotProduct_smul, e0, skew,
    rad_eq_one.mp (rad_dir hp)]

lemma drift_ln (f : Current) {p : V 3} (hp : p ≠ 0) :
    fderiv ℝ ln p (drift f p) = f.r (lat p) := by
  rw [f_ln hp, drift_dot f hp, inv_mul_cancel_left₀ (rad_eq_zero.not.mpr hp)]

lemma drift_dir (f : Current) {p : V 3} (hp : p ≠ 0) :
    fderiv ℝ dir p (drift f p) = tangent f p := by
  rw [fderiv_dir hp, drift_dot f hp, drift, ← smul_smul, ← smul_sub]
  simp [rad_eq_zero.not.mpr hp]

lemma drift_lat (f : Current) {p : V 3} (hp : p ≠ 0) :
    fderiv ℝ lat p (drift f p) = f.v (lat p) := by
  rw [f_lat hp, drift_dir f hp]
  simp [tangent, e, spin_z, pole, Current.v, lat]
  ring

section
variable [Request] [Design] [Scene]

lemma rad_probe : Probe rad := fun _ hp => hp.of_smooth fun _ => contDiffAt_rad

lemma dir_probe : Probe dir := fun _ hp => hp.of_smooth fun _ => contDiffAt_dir

lemma e_probe : Probe e := fun _ hp => hp.of_smooth fun _ ne =>
  contDiffAt_const.sub ((smooth_lat ne).smul (contDiffAt_dir ne))

lemma ln_probe : Probe ln := fun _ hp => hp.of_smooth fun _ => smooth_ln

lemma lat_probe : Probe lat := fun _ hp => hp.of_smooth fun _ => smooth_lat

attribute [scoped price_def] cost dotSize horizon

lemma strip_lat (g : Hy (ℝ → F)) (hg : ∀ z : Hy ℝ, Ev (z ∈ strip) → AllJetAt fee 1 g z) :
    Probe (fun x => g (lat x)) :=
  fun p hp => (lat_probe p hp).comp_left (hg _ (.of_forall (lat_mem p)))

lemma Mild.probe {g : Hy (ℝ → ℝ)} (h : Mild fee g) : Probe (fun x => g (lat x)) :=
  strip_lat g fun _ => h.jet

private lemma paid_mild {g : Hy (ℝ → ℝ)} (s : Ev (ContDiff ℝ ∞ g))
    (h : ∀ n : ℕ, Ev (∀ z ∈ strip, jnorm n g z ≤ cost n)) : Mild fee g where
  sm := s
  jet hz n := JetAt.of_bound (B := cost n) (by price []) (by
    filter_upwards [hz, s, h n] with _ hz c a
    exact ⟨(c.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, a _ hz⟩)

variable [Book] [Rudder] [Clearance]
lemma steady : Calm fee Rudder.now.v horizon dotSize where
  safe := (Clearance.guard 0).mono fun g => g.safe
  time := by price []
  delta := by price []
  jet := (paid_mild ((Clearance.guard 0).mono fun g => g.safe.smooth)
    (fun n => (Clearance.guard n).mono fun g => g.bv)).jet

lemma r_mild : Mild fee Rudder.now.r :=
  paid_mild ((Clearance.guard 0).mono fun g => g.smooth)
    (fun n => (Clearance.guard n).mono fun g => g.br)

variable [RudderOK]
lemma u_mild : Mild fee Rudder.now.u :=
  paid_mild (RudderOK.base.mono fun g => g.smooth_u)
    (fun n => (Clearance.guard n).mono fun g => g.bu)

lemma spin_mild : Mild fee Rudder.now.spin :=
  paid_mild (RudderOK.base.mono fun g => g.smooth_spin)
    (fun n => (Clearance.guard n).mono fun g => g.bs)

lemma tangent_probe : Probe (tangent Rudder.now) := by
  intro p hp
  unfold tangent
  jgrow [u_mild.probe p hp, e_probe p hp, spin_mild.probe p hp, (dir_probe p hp).map spin]

lemma drift_probe : Probe (drift Rudder.now) := by
  intro p hp
  unfold drift
  jgrow [tangent_probe p hp, dir_probe p hp, r_mild.probe p hp, rad_probe p hp]

end

/-! ## Radial cocycle -/

def Fits (T : ℝ) (i : ℤ) := |time i| ≤ T

lemma between {T : ℝ} {i j k : ℤ} (a : Fits T i) (b : Fits T k)
    (ij : i ≤ j) (jk : j ≤ k) : Fits T j :=
  abs_le.mpr ⟨(abs_le.mp a).1.trans (mul_le_mul_of_nonneg_right
    (Int.cast_le.mpr ij) Real.pi_pos.le),
    (mul_le_mul_of_nonneg_right (Int.cast_le.mpr jk) Real.pi_pos.le).trans (abs_le.mp b).2⟩

structure Step (T : ℝ) (i j : ℤ) : Prop where
  fst : Fits T i
  snd : Fits T j
  cases_ : j = i + 1 ∨ i = j + 1

lemma Step.symm {T : ℝ} {i j} (h : Step T i j) : Step T j i :=
  ⟨h.snd, h.fst, h.cases_.symm⟩

def dur [Tempo] (i j : ℤ) : ℝ := tick * (i - j : ℝ)

lemma dur_pos [Tempo] {i j : ℤ} (h : 0 < tick) (lt : j < i) : 0 < dur i j :=
  mul_pos h (sub_pos.mpr (Int.cast_lt.mpr lt))

lemma dur_future [Tempo] (i : ℤ) : dur (i+1) i = tick := by simp [dur]
lemma dur_past [Tempo] (i : ℤ) : dur i (i+1) = -tick := by simp [dur]

lemma Step.dur_abs [Tempo] {T : ℝ} {i j} (h : Step T i j) :
    |dur i j| = |tick| := by
  rcases h.cases_ with rfl|rfl <;> simp [dur_future, dur_past]

structure Valid (g : Metric) (T : ℝ) : Prop extends Returns g T where
  ne (i j) {p} : p ≠ 0 → mark g i j p ≠ 0
  scale (i j) {p} : p ≠ 0 → ∀ {a : ℝ}, 0 < a → mark g i j (a • p) = a • mark g i j p
  self (i) {p} : p ≠ 0 → mark g i i p = p

lemma valid [FlowTheory] {g : Metric} {T} (a : Good g) (b : Returns g T) : Valid g T where
  toReturns := b
  ne _ _ _ hp := a.flow_ne .pos _ _ hp
  scale _ _ p hp _ ha := congrArg Prod.snd (a.flow_smul .pos _ _ (p:=(1, p)) hp ha)
  self _ p hp := congrArg Prod.snd (a.flow_self .pos _ (p:=(1, p)) hp)

namespace Valid
variable {g : Metric} {T} (h : Valid g T) {p : V 3}
include h

lemma scale_dir (i j) (hp : p ≠ 0) :
    mark g i j p = rad p • mark g i j (dir p) := by
  rw [← h.scale i j (dir_eq_zero.not.mpr hp) (rad_pos_iff.mpr hp), rad_smul_dir]

lemma diff {i j} (hi : Fits T i) (hj : Fits T j) (hp : p ≠ 0) :
    DifferentiableAt ℝ (mark g i j) p :=
  (h.smooth hi hj p hp).differentiableAt (by simp)

lemma cancel {i j} (hi : Fits T i) (hj : Fits T j) (hp : p ≠ 0) :
    mark g j i (mark g i j p) = p :=
  (h.cocycle hi hj hi _ hp).trans (h.self _ hp)

end Valid

section Step
variable [Request] [Design] [Scene] {g : Hy Metric} {T : Hy ℝ}
    {i j : Hy ℤ} {p : Hy (V 3)}

omit [Request] [Design] [Scene] in
/-- Short-ray jet bound applies here since we start and end away
from the wall. -/
lemma crossing [CrossTheory] (c : Close g) (rtn : Ev (Returns g T))
    (s : Ev (Step T i j)) (hp : Shell p) : AllJetAt Budget.base 1 (mark g i j) p := by
  let x : Hy (V 3 → Args) := fun p => (time i, time j, pack (1, p))
  have a : AllJetAt Budget.base 1 (joint g .pos) (x p) := by
    intro n
    obtain ⟨r, R, pos, w⟩ := hp.range
    obtain ⟨C, _, m⟩ := c.crossing n π (min r 1) (max R 1) (by positivity) 1 (by norm_num)
    apply JetAt.of_bound (B := C) (.const C)
    filter_upwards [rtn, s, hp.ne, w, m] with k b f ne h m
    have in_leg : x p ∈ legs π (min r 1) (max R 1) := by
      refine ⟨?_, ⟨?_, (min_le_left ..).trans h.1, h.2.trans (le_max_left ..)⟩⟩
      · change |time j - time i| ≤ π
        rcases f.cases_ with e|e <;> rw [e] <;> simp [Yard.time, add_mul, abs_of_pos Real.pi_pos]
      · change rad (1:S3).1 ∈ _
        rw [rad_eq_one.mpr (1:S3).2]
        exact ⟨min_le_right .., le_max_right ..⟩
    have d : 1 ≤ |reQ (joint g .pos (x p)).1| := by
      simp only [joint, x, liftFlow_pack]
      rw [b.ray f.fst f.snd 1 (.inl rfl) p ne]
      split
      · change 1 ≤ |(1:ℝ)|; simp
      · change 1 ≤ |(-1:ℝ)|; simp
    obtain ⟨sm, n⟩ := (m .pos _ in_leg d).off (show (1:ℝ) ≠ 0 by norm_num)
    exact ⟨sm.of_le (WithTop.coe_le_coe.mpr le_top), n⟩
  have b : AllJetAt Budget.base 1 (fun q => x q - x p) p := by
    have u : ‖p‖ ≲[Budget.base] 1 := by aprice [hp]
    simp only [x, pack, Prod.mk_sub_mk, sub_self]
    exact .prodMk .zero (.prodMk .zero (.prodMk .zero ((AllJetAt.id u).sub (.const u))))
  refine ((a.comp_centered (f:=x) b).snd).congr (.of_forall (.of_forall fun y => ?_))
  simp only [joint, x, liftFlow_pack]
  rfl

variable [Pace] [Rudder]

/-- Hypotheses on the exact returns and times under study. -/
structure Trial (g : Hy Metric) (T : Hy ℝ) : Prop where
  valid : Ev (Valid g T)
  range : Ev (M ^ (-1.005 : ℝ) ≤ T)
  fit : Ev (∀ i, Fits T i → Fits T (i+1) → ∀ p, rad p = 1 →
    ‖mark g i (i+1) p - (p - tick • Rudder.now.vec p)‖ ≤ M ^ (1.05 : ℝ))
  short {i j : Hy ℤ} : Ev (Step T i j) → ∀ {p : Hy (V 3)}, Shell p →
    AllJetAt Budget.base 1 (mark g i j) p

namespace Trial
variable (h : Trial g T)
include h

lemma image (s : Ev (Step T i j)) (hp : Shell p) : Shell (mark g i j p) := by
  let q : Hy (V 3) := mark g i j p
  have e : Ev (p = rad q • mark g j i (dir q) ∧ rad (dir q) = 1) := by
    filter_upwards [h.valid, s, hp.ne] with _ v f hp
    have ne : q ≠ 0 := v.ne _ _ hp
    exact ⟨(v.cancel f.fst f.snd hp).symm.trans (v.scale_dir _ _ ne), rad_dir ne⟩
  have d := h.short (s.mono Step.symm) (show Shell (dir q) by aprice [(ev_and.mp e).2])
  have a : Ev (rad p = |rad q| * rad (mark g j i (dir q))) :=
    e.mono fun s => (congrArg rad s.1).trans (rad_smul ..)
  aprice [hp, a, d.val, (h.short s hp).val]

private lemma past (s : Ev (Step T i j)) (ij : Ev (j = i+1)) (hp : Shell p) :
    ‖mark g i j p - p - dur i j • drift Rudder.now p‖ ≲[fee] M ^ (1.05 : ℝ) := by
  have a : Ev (‖mark g i j p - p - dur i j • drift Rudder.now p‖ ≤ rad p * M^(1.05:ℝ)) := by
    filter_upwards [h.valid, h.fit, s, ij, hp.ne] with _ v fit s e ne
    have d := fit i s.fst (e ▸ s.snd) _ (rad_dir ne)
    have dp : drift Rudder.now p = rad p • Rudder.now.vec (dir p) := by
      unfold drift Current.vec
      dsimp only
      rw [add_assoc]
      rfl
    rw [v.scale_dir _ _ ne, e, dur_past, dp, smul_comm (-tick) (rad p)]
    conv_lhs => arg 1; arg 1; rhs; rw [← rad_smul_dir p]
    rw [← smul_sub, ← smul_sub, neg_smul, sub_sub, ← sub_eq_add_neg,
      norm_smul, Real.norm_of_nonneg (rad_nonneg _)]
    exact mul_le_mul_of_nonneg_left d (rad_nonneg _)
  aprice [hp, a]

variable [Book] [Clearance] [RudderOK] [Sparse] [PaceOK]

omit h [Book] [Clearance] [RudderOK] [Rudder] in
lemma step_dur (s : Ev (Step T i j)) :
    dur i j ≐[fee] M ∧ dur i j ≺[fee] 1 := by
  price [s.mono Step.dur_abs, tick_size]

omit h [Book] [Clearance] [RudderOK] [Rudder] [Pace] [PaceOK] in
private lemma err_size :
    M^2 ≲[fee] M^(1.05:ℝ) ∧ M^(1.05:ℝ) ≺[fee] M := by price []

private lemma error (s : Ev (Step T i j)) (hp : Shell p) :
    ‖mark g i j p - p - dur i j • drift Rudder.now p‖ ≲[fee] M ^ (1.05 : ℝ) := by
  rcases ev_or.mp (s.mono Step.cases_) with a|a
  · exact h.past s a hp
  let q : Hy (V 3) := mark g i j p
  let X : Hy (V 3 → V 3) := drift Rudder.now
  have b : Shell q := h.image s hp
  have e : ‖q - p - dur i j • X q‖ ≲[fee] M ^ (1.05:ℝ) := by
    refine Budget.Bound.trans (.of_ev_eq ?_) (h.past (s.mono Step.symm) a b)
    filter_upwards [s, h.valid, hp.ne] with _ s v hp
    have neg : dur j i = -dur i j := by unfold dur; ring
    change ‖q - p - dur i j • X q‖ = ‖mark g j i q - q - dur j i • X q‖
    rw [← norm_neg, show mark g j i q = p from v.cancel s.fst s.snd hp, neg, neg_smul]
    congr 1; abel
  have near : ‖q-p‖ ≲[fee] M := by vgrow! [e, (drift_probe _ b).val, step_dur s, err_size]
  have id : Ev (q-p-dur i j • X p = (q-p-dur i j • X q) + dur i j • (X q - X p)) :=
    .of_forall (by intro; rw [smul_sub]; abel)
  vgrow [id, e, near, drift_probe.lip hp b, step_dur s, err_size]

/-- Velocity of observable. Use this bundle so estimates always
refer to actual infinitesimal predictions. -/
structure Law (f w : Hy (V 3 → F)) : Prop where
  probe : Probe f
  speed : Probe w
  eqn : Ev (∀ p : V 3, p ≠ 0 → fderiv ℝ f p (drift Rudder.now p) = w p)

/-- Change in any observable, through an error of smaller order,
in high jets. -/
lemma observe {f w : Hy (V 3 → F)} (l : Law f w)
    (s : Ev (Step T i j)) (hp : Shell p) :
    AllJetAt fee (M^(1.02:ℝ)) (fun p => f (mark g i j p) - f p - dur i j • w p) p := by
  refine (AllJetAt.interp (A:= M^(1.05:ℝ)) (B:=1) (θ:=0.01)
    ?_ ?_ (by norm_num) (by norm_num)).mono (by price [])
  · intro x near
    have b := hp.halo near
    let y : Hy (V 3) := mark g i j x
    have e := h.error s b
    have a : ‖y-x‖ ≲[fee] M := by vgrow! [e, (drift_probe _ b).val, step_dur s, err_size]
    have d := l.probe.lin b (a.trans_strict M_tiny)
    have id : Ev (f y - f x - dur i j • w x =
        f y - f x - fderiv ℝ f x (y-x) + fderiv ℝ f x (y-x-dur i j • drift Rudder.now x)) := by
      filter_upwards [b.ne, l.eqn] with _ ne eqn
      rw [map_sub _ (y-x), map_smul, eqn _ ne]
      abel
    vgrow [id, a, d, e, err_size, (l.probe _ b).fderiv.val]
  · intro x near
    have b := hp.halo near
    jgrow [l.probe _ b, h.short s b, l.probe _ (h.image s b), step_dur s, l.speed _ b]

lemma increment {f w : Hy (V 3 → F)} (l : Law f w)
    (s : Ev (Step T i j)) (hp : Shell p) :
    AllJetAt fee tick (fun p => f (mark g i j p) - f p) p :=
  (((h.observe l s hp).mono (by price [tick_size])).add
    (((l.speed _ hp).const_smul (step_dur s).1.1).mono (by price [tick_size]))).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

omit h [Sparse] [Pace] [PaceOK]

lemma dir_law : Law dir (tangent Rudder.now) :=
  ⟨dir_probe, tangent_probe, .of_forall fun _ => drift_dir _⟩

omit [RudderOK]

lemma ln_law : Law ln (fun p => Rudder.now.r (lat p)) :=
  ⟨ln_probe, r_mild.probe, .of_forall fun _ => drift_ln _⟩

lemma lat_law : Law lat (fun p => Rudder.now.v (lat p)) :=
  ⟨lat_probe, steady.mild.probe, .of_forall fun _ => drift_lat _⟩

end Trial

end Step

/-! ## Stretched latitude coordinate

Rescale so the infinitesimal meridian stretching rate of the model
is its *saturated* derivative. The large prefactor additionally
suppresses coupling (the coordinate is very expensive).
-/

section Warp
variable [Request] [Design]

section
variable [Moment]

@[scoped price_def]
def stretch (f : Current) (z : ℝ) : ℝ :=
  d ^ (-(c 150 : ℝ)) / Real.sqrt (f.v z ^ 2 + dotSize ^ 2)

def warp (f : Current) (z : ℝ) : ℝ := ∫ y in (0:ℝ)..z, stretch f y

def wdot (f : Current) (z : ℝ) : ℝ := stretch f z * f.v z

variable {f : Current}

lemma stretch_sq_pos (f : Current) (z : ℝ) : 0 < f.v z ^ 2 + dotSize ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (Real.rpow_pos_of_pos d_pos _) _)

lemma stretch_sm (h : ContDiff ℝ ∞ f.v) : ContDiff ℝ ∞ (stretch f) :=
  contDiff_const.div (((h.pow _).add contDiff_const).sqrt
    (fun z => (stretch_sq_pos f z).ne')) (fun z => (Real.sqrt_pos.mpr (stretch_sq_pos f z)).ne')

lemma warp_deriv (h : ContDiff ℝ ∞ f.v) (z : ℝ) : HasDerivAt (warp f) (stretch f z) z :=
  let c := (stretch_sm h).continuous
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter ..) c.continuousAt

lemma wdot_deriv (h : ContDiff ℝ ∞ f.v) (z : ℝ) :
    HasDerivAt (wdot f) (satRate f.v dotSize z * stretch f z) z := by
  have d0 := (h.differentiable (by simp) z).hasDerivAt
  have pos := stretch_sq_pos f z
  have s0 := Real.sqrt_pos.mpr pos
  have a := ((d0.pow 2).add_const (dotSize^2)).sqrt pos.ne'
  refine (((hasDerivAt_const _ (d ^ (-(c 150 : ℝ)))).div a s0.ne').mul d0).congr_deriv ?_
  dsimp only [satRate, stretch, Pi.pow_apply, Pi.div_apply]
  norm_num
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

omit [Request] [Design] [Moment] in
lemma chain_lat {g : ℝ → ℝ} {p : V 3} {w : ℝ}
    (hp : p ≠ 0) (h : HasDerivAt g w (lat p)) (v : V 3) :
    fderiv ℝ (fun q => g (lat q)) p v = w * fderiv ℝ lat p v := by
  rw [mul_comm]
  exact DFunLike.congr_fun (h.hasFDerivAt.comp p
    ((smooth_lat hp).differentiableAt (by simp)).hasFDerivAt).fderiv v

end

section
variable [Scene] [Rudder] [Book] [Clearance]

lemma stretch_mild : Mild fee (stretch Rudder.now) where
  sm := steady.mild.sm.mono stretch_sm
  jet {z} hz := by
    have a : dotSize^2 ≲[fee] 1 := by price []
    have b : AllJetAt fee 1 (fun y => Rudder.now.v y ^ 2 + dotSize ^ 2) z := by
      jgrow [steady.jet hz, a]
    have c0 : AllJetAt fee 1 (fun y => Real.sqrt (Rudder.now.v y ^ 2 + dotSize ^ 2)) z :=
      fun n => (JPrice.sqrt (b n) (by price [])).mono (by price [])
    have c1 : d^(-(c 150:ℝ)) ≲[fee] 1 := by price []
    have c2 : 1 ≲[fee] Real.sqrt (Rudder.now.v z ^ 2 + dotSize ^ 2) := by price []
    unfold stretch
    jgrow [c0, c1, c2]

lemma warp_probe : Probe (fun p => warp Rudder.now (lat p)) := by
  apply strip_lat
  intro z hz n
  have e : Ev (warp Rudder.now 0 = 0) := .of_forall (by simp [warp])
  have v := strip_lip (steady.mild.sm.mono warp_deriv) (fun _ => stretch_mild.cost)
    hz (y:=0) (.of_forall ⟨by norm_num, by norm_num⟩)
  refine (JetAt.of_hasFDerivAt ((stretch_mild.jet hz n).map
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)))
    ?_ ?_).of_le (.of_forall (Nat.le_succ _))
  · ugrow [e, v, show Ev (|z| ≤ 1) from hz.mono fun h => abs_le.mpr h]
  · exact steady.mild.sm.mono fun h => .of_forall fun y => (warp_deriv h y).hasFDerivAt

lemma warp_law : Trial.Law (fun p => warp Rudder.now (lat p))
    (fun p => wdot Rudder.now (lat p)) where
  probe := warp_probe
  speed p hp := ((stretch_mild.probe p hp).mul (steady.mild.probe p hp)).mono (by ugrow [])
  eqn := steady.mild.sm.mono fun h p hp => by
    rw [chain_lat hp (warp_deriv h _), drift_lat _ hp]
    rfl

end

/-! ## Frame and infinitesimal length -/

section
variable [Moment]

def blade (f : Current) (p : V 3) := stretch f (lat p) • e p

def frame (f : Current) (p : V 3) : Mat 3 3 :=
  1 + Matrix.vecMulVec (blade f p) (blade f p)

/-- Squared length on relative variations. -/
def normsq (f : Current) (p v : V 3) : ℝ :=
  (rad p)⁻¹^2 * bil (frame f p) v v

lemma frame_symm (f : Current) (p : V 3) : (frame f p).IsSymm :=
  Matrix.isSymm_one.add (Matrix.transpose_vecMulVec ..)

lemma frame_bil (f : Current) (p v : V 3) :
    bil (frame f p) v v = rad v ^ 2 + (blade f p ⬝ᵥ v)^2 := by
  rw [bil, frame, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_add, rad_sq]
  have s (r : ℝ) (u : V 3) : MulOpposite.op r • u = r • u := funext fun i => mul_comm _ _
  rw [s, dotProduct_smul, dotProduct_comm v (blade f p), smul_eq_mul, pow_two]

lemma frame_scale (f : Current) (p : V 3) {a : ℝ} (ha : 0 < a) :
    frame f (a • p) = frame f p := by
  simp only [frame, blade, e, lat, dir_smul ha]

lemma normsq_lo (f : Current) (p v : V 3) : (rad v / rad p)^2 ≤ normsq f p v := by
  rw [normsq, frame_bil, div_eq_inv_mul, mul_pow]
  gcongr; exact le_add_of_nonneg_right (sq_nonneg _)

lemma normsq_scale (f : Current) (p v : V 3) (a : ℝ) :
    normsq f p (a • v) = a^2 * normsq f p v := by
  rw [normsq, normsq, frame_bil, frame_bil, rad_smul, dotProduct_smul,
    smul_eq_mul, mul_pow, sq_abs]
  ring

lemma normsq_hom (f : Current) (p v : V 3) {a : ℝ} (ha : 0 < a) :
    normsq f (a • p) (a • v) = normsq f p v := by
  rw [normsq_scale, normsq, normsq, frame_scale _ _ ha, rad_smul,
    abs_of_pos ha, mul_inv, mul_pow, mul_assoc, ← mul_assoc, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

lemma normsq_obs {f : Current} (h : ContDiff ℝ ∞ f.v) {p : V 3} (hp : p ≠ 0) (v : V 3) :
    normsq f p v = fderiv ℝ ln p v ^ 2 + rad (fderiv ℝ dir p v)^2 +
      fderiv ℝ (fun q => warp f (lat q)) p v ^ 2 := by
  rw [normsq, frame_bil, chain_lat hp (warp_deriv h _), lat_form hp,
    f_ln hp, fderiv_dir hp, rad_smul, mul_pow (|_|), sq_abs, blade]
  simp only [rad_sq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, rad_eq_one.mp (rad_dir hp), dotProduct_comm v (dir p)]
  ring

/-- Stretching on a return. -/
def Growth (g : Metric) (f : Current) (i j : ℤ) (r : ℝ) :=
  ∀ p, p ≠ 0 → ∀ v, normsq f (mark g i j p) (fderiv ℝ (mark g i j) p v)
    ≤ Real.exp r * normsq f p v

variable {g : Metric} {T : ℝ} {f : Current} {i j k : ℤ} {a b : ℝ}

lemma Growth.tilt (s : Growth g f i j a) (le : a ≤ 2 * b) (h : Valid g T) :
    Tilt (mark g i j) (frame f) b := by
  intro p hp v
  dsimp only
  have z := (s p hp v).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr le)
    ((sq_nonneg _).trans (normsq_lo ..)))
  rw [normsq, normsq, inv_pow, inv_mul_le_iff₀
    (pow_pos (rad_pos_iff.mpr (h.ne i j hp)) _), two_mul b, Real.exp_add] at z
  exact z.trans_eq (by ring)

lemma Growth.comp (s : Growth g f i j a) (t : Growth g f j k b) (h : Valid g T)
    (hi : Fits T i) (hj : Fits T j) (hk : Fits T k) : Growth g f i k (b+a) := by
  intro p hp v
  have e : mark g j k ∘ mark g i j =ᶠ[𝓝 p] mark g i k :=
    (eventually_ne_nhds hp).mono fun _ => h.cocycle hi hj hk _
  rw [← e.fderiv_eq, fderiv_comp p (h.diff hj hk (h.ne i j hp)) (h.diff hi hj hp),
    ← h.cocycle hi hj hk p hp, Real.exp_add, mul_assoc]
  exact (t _ (h.ne i j hp) _).trans (mul_le_mul_of_nonneg_left (s p hp v) (Real.exp_pos _).le)

lemma growth_self (h : Valid g T) : Growth g f i i 0 := by
  intro p hp v
  have e : mark g i i =ᶠ[𝓝 p] id := (eventually_ne_nhds hp).mono fun _ => h.self i
  rw [e.eq_of_nhds, e.fderiv_eq, fderiv_id, Real.exp_zero, one_mul]; exact le_rfl

lemma growth_unit (h : Valid g T) (hi : Fits T i) (hj : Fits T j)
    (z : ∀ p, rad p = 1 → ∀ v, normsq f p v = 1 →
      normsq f (mark g i j p) (fderiv ℝ (mark g i j) p v) ≤ 1 + a) :
    Growth g f i j a := by
  intro p hp v
  have u (v : V 3) (hv : normsq f p v = 1) :
      normsq f (mark g i j p) (fderiv ℝ (mark g i j) p v) ≤ Real.exp a := by
    let r := (rad p)⁻¹
    have pos : 0 < r := inv_pos.mpr (rad_pos_iff.mpr hp)
    have d := z (r • p) (rad_dir hp) (r • v) ((normsq_hom _ _ _ pos).trans hv)
    have e : mark g i j ∘ (fun q => r • q) =ᶠ[𝓝 p] fun q => r • mark g i j q :=
      (eventually_ne_nhds hp).mono fun _ hq => h.scale i j hq pos
    have l := (((h.diff hi hj (smul_ne_zero pos.ne' hp)).hasFDerivAt).comp p
      ((hasFDerivAt_id p).const_smul r)).unique
      (((h.diff hi hj hp).hasFDerivAt.const_smul r).congr_of_eventuallyEq e)
    have w : fderiv ℝ (mark g i j) (r • p) (r • v) = r • fderiv ℝ (mark g i j) p v :=
      DFunLike.congr_fun l v
    rw [w, h.scale i j hp pos, normsq_hom _ _ _ pos, add_comm] at d
    exact d.trans (Real.add_one_le_exp _)
  by_cases ne : v = 0
  · simp [ne, normsq, frame_bil]
  have pos := (pow_pos (div_pos (rad_pos_iff.mpr ne) (rad_pos_iff.mpr hp)) 2).trans_le
    (normsq_lo f p v)
  have d := u ((Real.sqrt (normsq f p v))⁻¹ • v)
    (by rw [normsq_scale, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne'])
  rw [map_smul, normsq_scale, inv_pow, Real.sq_sqrt pos.le,
    inv_mul_le_iff₀ pos] at d
  exact d.trans_eq (mul_comm ..)

/-- The frame at zero is immaterial; ours agrees with equatorial values. -/
lemma blade_at_unit (f : Current) (p : V 3) :
    ∃ q, rad q = 1 ∧ blade f p = blade f q := by
  by_cases hp : p = 0
  · let q : V 3 := Pi.single 0 1
    have r : rad q = 1 := rad_eq_one.mpr (by simp [q])
    exact ⟨q, r, by simp [hp, blade, e, lat, dir_eq r, show q 2 = 0 from rfl]⟩
  exact ⟨dir p, rad_dir hp, by simp [blade, e, lat]⟩

end

section
variable [Scene] [Rudder] [Book] [Clearance]

lemma blade_probe : Probe (blade Rudder.now) :=
  fun _ hp => ((stretch_mild.probe _ hp).smul (e_probe _ hp)).mono (by ugrow [])

lemma frame_probe : Probe (frame Rudder.now) := by
  intro p hp
  refine AllJetAt.add (.const (.const ‖(1:Mat 3 3)‖)) ?_
  intro n
  exact JPrice.mat fun i j =>
    (((blade_probe _ hp).apply i).mul ((blade_probe _ hp).apply j) |>.mono (by ugrow [])) n

lemma frame_cost (p : Hy (V 3)) :
    rad (blade Rudder.now p) ≲[fee] 1 ∧ ‖frame Rudder.now p‖ ≲[fee] 1 := by
  obtain ⟨q, e⟩ := ev_exists.mp (.of_forall (blade_at_unit Rudder.now p))
  have b : Shell q := by aprice [(ev_and.mp e).1]
  exact ⟨.trans (.of_ev_eq (e.mono fun a => congrArg rad a.2))
      (by aprice [(blade_probe _ b).val]),
    .trans (.of_ev_eq (e.mono fun a => by rw [frame, a.2]; rfl)) (frame_probe _ b).val⟩

lemma metric_cost (p v : Hy (V 3)) : normsq Rudder.now p v ≐[fee] (rad v / rad p)^2 := by
  simp only [normsq, frame_bil]
  aprice [(frame_cost p).1, dot_bound (blade Rudder.now p) v]

end

/-! ## Infinitesimal stretching -/

variable [Scene] [Rudder]
local notation "R" => Rudder.now
local notation "D" => fderiv ℝ

omit [Scene] [Rudder] in
lemma tangent_variation [Moment] {f : Current} (c : f.Base) {p : V 3} (hp : p ≠ 0) (v : V 3) :
    let t := D dir p v; let a := D lat p v; let z := lat p
    t ⬝ᵥ (D (tangent f) p v) = -(z * f.u z) * rad t ^ 2 +
      a * (deriv f.u z * a + deriv f.spin z * (t ⬝ᵥ spin (dir p))) := by
  intro t a z
  have ort : t ⬝ᵥ dir p = 0 := by
    rw [show t = _ from fderiv_dir hp v, smul_dotProduct, sub_dotProduct,
      smul_dotProduct, rad_eq_one.mp (rad_dir hp), dotProduct_comm v (dir p)]
    simp
  have et : t ⬝ᵥ e p = a := by
    rw [e, dotProduct_sub, dotProduct_smul, ort, smul_zero, sub_zero,
      dotProduct_comm, pole_dot]
    exact (f_lat hp v).symm
  have L := ((smooth_lat hp).differentiableAt (by simp)).hasFDerivAt
  have N := (differentiableAt_dir hp).hasFDerivAt
  have ht := ((c.smooth_u.differentiable (by simp) z |>.hasDerivAt.hasFDerivAt.comp p L).smul
    ((hasFDerivAt_const pole p).sub (L.smul N))).add
    ((c.smooth_spin.differentiable (by simp) z |>.hasDerivAt.hasFDerivAt.comp p L).smul
      (spin.hasFDerivAt.comp p N))
  have e' : D (tangent f) p v =
      f.u z • ((0 : V 3) - (z • t + a • dir p)) + (a * deriv f.u z) • e p +
      (f.spin z • spin t + (a * deriv f.spin z) • spin (dir p)) :=
    DFunLike.congr_fun ht.fderiv v
  rw [e', rad_sq]
  simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_zero, smul_eq_mul,
    ort, et, skew]
  ring

variable [Book] [Clearance] [RudderOK]

/-- Half the predicted variation of squared length along a step,
per slow future time. -/
def score [UIdx] (p v : V 3) : ℝ :=
  D ln p v * D (fun q => Rudder.now.r (lat q)) p v +
  (D dir p v ⬝ᵥ D (tangent R) p v) +
  D (fun q => warp R (lat q)) p v * D (fun q => wdot R (lat q)) p v

variable {p v : Hy (V 3)}

lemma score_rate (hp : Shell p) (hv : Ev (normsq R p v = 1)) :
    Ev (-(10 * allowance) ≤ score p v ∧ score p v ≤ 2*d^(1/5:ℝ)) := by
  let k : Hy ℝ := D ln p v
  let t : Hy (V 3) := D dir p v
  let w : Hy ℝ := D (fun q => warp R (lat q)) p v
  let a : Hy ℝ := D lat p v
  let z : Hy ℝ := lat p
  let cross : Hy ℝ := a * (k * deriv Rudder.now.r z + deriv Rudder.now.u z * a +
    deriv Rudder.now.spin z * (t ⬝ᵥ spin (dir p)))
  have s : Ev (score p v = -(z * Rudder.now.u z) * rad t ^ 2 +
      satRate Rudder.now.v dotSize z * w^2 + cross) := by
    filter_upwards [hp.ne, RudderOK.base, steady.mild.sm] with _ ne c m
    dsimp only [score, z, t, w, cross, a, k]
    rw [chain_lat ne (c.smooth_r.differentiable (by simp) _).hasDerivAt,
      tangent_variation c ne v, chain_lat ne (warp_deriv m _), chain_lat ne (wdot_deriv m _)]
    ring
  have obs : Ev (k^2 + rad t ^ 2 + w^2 = 1 ∧ w = stretch R z * a) := by
    filter_upwards [hp.ne, hv, steady.mild.sm] with _ ne b m
    exact ⟨(normsq_obs m ne v).symm.trans b, chain_lat ne (warp_deriv m _) v⟩
  have zm : Ev (|z| ≤ 1) := .of_forall (abs_le.mpr (lat_mem p))
  have g := Clearance.guard 0
  have u := g.mono fun h => h.size z (lat_mem p)
  have ang : Ev (0 ≤ z * Rudder.now.u z ∧ z * Rudder.now.u z ≤ allowance) := by
    filter_upwards [g, u, zm] with _ c b a
    refine ⟨c.dir _ (lat_mem p), (le_abs_self _).trans ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a).trans b
  have vel : Rudder.now.v z ≲ 1 := by unfold Current.v; aprice [zm, u]
  have sz : Ev (|k| ≤ 1 ∧ rad t ^ 2 ≤ 1 ∧ w ^ 2 ≤ 1) := by
    aprice [(ev_and.mp obs).1]
  have a0 : a ≲ d^(c 150 : ℝ) := by price [vel, (ev_and.mp obs).2, sz]
  have sd : rad (spin (dir p)) ≲ 1 := by
    aprice [hp.ne.mono rad_dir, Ev.of_forall (spin.le_opNorm (dir p))]
  have slope := (RudderOK.base.and zm).mono fun h => h.1.slope z h.2
  have cross0 : Ev (|cross| ≤ d^(1/5:ℝ)) := by
    unfold cross
    price [slope, dot_bound t (spin (dir p)), sd, sz, a0]
  have small : Ev (0 ≤ d^(1/5:ℝ) ∧ d^(1/5:ℝ) ≤ allowance) := by price [allowance_gt]
  filter_upwards [g, cross0, s, ang, sz, small] with _ c b f u m d
  have a := c.damping z (lat_mem p)
  have i₁ := (mul_le_of_le_one_right u.1 m.2.1).trans u.2
  have i₂ := mul_nonneg u.1 (sq_nonneg (rad t))
  have i₃ := (mul_le_mul_of_nonneg_right a.2 (sq_nonneg w)).trans
    (mul_le_of_le_one_right d.1 m.2.2)
  have i₄ := (mul_le_mul_of_nonneg_right (neg_le.mp a.1) (sq_nonneg w)).trans
    (mul_le_of_le_one_right (by linarith only [allowance_gt]) m.2.2)
  constructor <;> linarith only [f, i₁, i₂, i₃, i₄, d.1, d.2, abs_le.mp b]

namespace Trial
variable [Sparse] [Pace] [PaceOK] {g : Hy Metric} {T : Hy ℝ} {i j : Hy ℤ}
    (h : Trial g T) (s : Ev (Step T i j)) (hp : Shell p) (hv : Ev (normsq R p v = 1))
include h s hp hv

private lemma drift_obs {f w : Hy (V 3 → F)} (l : Law f w) :
    let u : Hy F := D f p v
    let y : Hy F := D f (mark g i j p) (D (mark g i j) p v)
    let b : Hy F := D w p v
    (‖y - u - dur i j • b‖ ≺[fee] tick) ∧ (‖y-u‖ ≲[fee] tick) ∧ (‖u‖ ≲[fee] 1) := by
  intro u y b
  let E : Hy (V 3 → F) := fun p => f (mark g i j p) - f p - dur i j • w p
  have e : Ev (D E p v = y - u - dur i j • b) := by
    filter_upwards [h.valid, s, hp.ne, (l.probe _ hp 1).cd,
      (l.probe _ (h.image s hp) 1).cd, (l.speed _ hp 1).cd] with _ c s ne x y z
    exact DFunLike.congr_fun (((((y.differentiableAt (by simp)).hasFDerivAt.comp p
      (c.diff s.fst s.snd ne).hasFDerivAt).sub (x.differentiableAt (by simp)).hasFDerivAt).sub
      ((z.differentiableAt (by simp)).hasFDerivAt.const_smul (dur i j)))).fderiv v
  have v0 : ‖v‖ ≲[fee] 1 := by aprice [metric_cost p v, hv, hp]
  have a := (h.observe l s hp).fderiv.val.trans_strict
    (show M^(1.02:ℝ) ≺[fee] tick by price [tick_size])
  dsimp only [u, b] at e ⊢
  vgrow! [e, a, v0, (l.probe _ hp).fderiv.val, (l.speed _ hp).fderiv.val, tick_size, step_dur s]

private lemma scalar_sq {f w : Hy (V 3 → ℝ)} (l : Law f w) :
    let u : Hy ℝ := D f p v
    let y : Hy ℝ := D f (mark g i j p) (D (mark g i j) p v)
    let b : Hy ℝ := D w p v
    y^2 - u^2 - 2*dur i j*(u*b) ≺[fee] tick := by
  intro u y b
  have a := h.drift_obs s hp hv l
  dsimp only [smul_eq_mul] at a
  have e : Ev (y^2 - u^2 - 2*dur i j*(u*b) = (y-u)^2 + 2*u*(y-u-dur i j*b)) :=
    .of_forall (by intro; ring)
  ugrow [a, e, M_tiny, tick_size]

private lemma dir_sq :
    let u : Hy (V 3) := D dir p v
    let y : Hy (V 3) := D dir (mark g i j p) (D (mark g i j) p v)
    let b : Hy (V 3) := D (tangent R) p v
    rad y^2 - rad u^2 - 2*dur i j*(u ⬝ᵥ b) ≺[fee] tick := by
  intro u y b
  have a := h.drift_obs s hp hv dir_law
  dsimp only at a
  have e : Ev (rad y^2 - rad u^2 - 2*dur i j*(u ⬝ᵥ b) =
      rad (y-u)^2 + 2 * (u ⬝ᵥ (y-u-dur i j • b))) := .of_forall (by
    intro
    simp only [rad_sq, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm y u]
    ring)
  aprice [e, a, dot_bound u (y-u-dur i j • b), M_tiny, tick_size]

lemma normsq_change :
    normsq R (mark g i j p) (D (mark g i j) p v) - 1 -
      dur i j*(2*score p v) ≺[fee] tick := by
  have a := h.scalar_sq s hp hv ln_law
  have b := h.dir_sq s hp hv
  have c := h.scalar_sq s hp hv warp_law
  dsimp only at a b c
  have d := (a.add b).add c
  refine Budget.Bound.trans_strict (.of_ev_eq ?_) d
  filter_upwards [hp.ne, hv, steady.mild.sm, h.valid] with _ ne hv sm g
  rw [← hv, normsq_obs sm ne, normsq_obs sm (g.ne _ _ ne), score]
  ring

omit hp hv

omit h s [Rudder] [Book] [Clearance] [RudderOK] [Sparse] [Pace] [PaceOK] in
private lemma upper {x y t lo hi : Hy ℝ}
    (h : x - t*y ≺[fee] t) (a : Ev (lo + d ≤ y ∧ y ≤ hi - d)) :
    Ev (x ≤ max (t * hi) (t * lo)) := by
  have w : Ev (x - t*y ≤ |t| * d) := by price [h]
  filter_upwards [w, a] with _ w a
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at w
    apply le_max_of_le_left
    linarith only [w, mul_le_mul_of_nonneg_left a.2 p]
  · rw [abs_of_nonpos p] at w
    apply le_max_of_le_right
    linarith only [w, mul_le_mul_of_nonpos_left a.1 p]

variable [AstroSize]

lemma step_growth :
    Ev (Growth g R i j (max (dur i j * horizon⁻¹) (dur i j * -(c 160:ℝ)))) := by
  have d : Ev (∀ p, rad p = 1 → ∀ v, normsq R p v = 1 →
      normsq R (mark g i j p) (D (mark g i j) p v) ≤
        1 + max (dur i j * horizon⁻¹) (dur i j * -(c 160:ℝ))) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun a => ev_forall.mpr fun v => ev_imp.mpr fun b => ?_
    have hp : Shell p := by aprice [a]
    simp only [← sub_le_iff_le_add']
    refine upper (y:=2*score p v) ?_ ?_
    · ugrow [h.normsq_change s hp b, s.mono Step.dur_abs]
    · have slop : Ev (4*d^(1/5:ℝ) ≤ horizon⁻¹ - d ∧ d ≤ 1) := by price []
      filter_upwards [score_rate hp b, slop] with _ r d
      constructor <;> linarith only [d, r, allowance_gt, AstroSize.large]
  filter_upwards [d, s, h.valid] with _ d s c
  exact growth_unit c s.fst s.snd d

omit s
lemma step_energy (s : Ev (Step T i j)) (hp : Shell p) :
    Ev (ln (mark g i j p) - ln p ≤ max (dur i j * (c 160:ℝ)) (dur i j * 1.001)) := by
  have a := (h.observe ln_law s hp).val
  dsimp only [smul_eq_mul] at a
  refine upper (y:=Rudder.now.r (lat p)) (by price [a, step_dur s]) ?_
  have small : Ev (d ≤ 0.001) := by price []
  filter_upwards [Clearance.guard 0, small] with _ g s
  constructor <;> linarith only [g.energy _ (lat_mem p), s, allowance_gt, AstroSize.large]

end Trial

end Warp

/-! ## Accumulation -/

def gain (g : Metric) (i j : ℤ) (p : V 3) :=
  ln (mark g i j p) - ln p

section

variable {g : Metric} {T : ℝ} {i j k : ℤ} {p : V 3}

lemma Valid.gain_scale (h : Valid g T) (i j) (hp : p ≠ 0) {a : ℝ} (ha : 0 < a) :
    gain g i j (a • p) = gain g i j p := by
  unfold gain ln
  rw [h.scale i j hp ha, rad_smul, rad_smul, abs_of_pos ha,
    Real.log_mul ha.ne' (rad_eq_zero.not.mpr hp),
    Real.log_mul ha.ne' (rad_eq_zero.not.mpr (h.ne i j hp)), add_sub_add_left_eq_sub]

lemma Valid.gain_dir (h : Valid g T) (i j) (hp : p ≠ 0) :
    gain g i j (dir p) = gain g i j p :=
  h.gain_scale i j hp (inv_pos.mpr (rad_pos_iff.mpr hp))

lemma Valid.gain_rad (h : Valid g T) (i j) (hp : p ≠ 0) :
    rad (mark g i j p) = rad p * Real.exp (gain g i j p) := by
  rw [gain, ln, ln, Real.exp_sub, Real.exp_log (rad_pos_iff.mpr hp),
    Real.exp_log (rad_pos_iff.mpr (h.ne i j hp)), mul_div_cancel₀ _ (rad_eq_zero.not.mpr hp)]

lemma Valid.gain_self (h : Valid g T) (i) (hp : p ≠ 0) : gain g i i p = 0 := by
  rw [gain, h.self i hp, sub_self]

lemma Valid.gain_add (h : Valid g T) (hi : Fits T i) (hj : Fits T j) (hk : Fits T k) (hp : p ≠ 0) :
    gain g i k p = gain g j k (mark g i j p) + gain g i j p := by
  unfold gain
  rw [h.cocycle hi hj hk _ hp, sub_add_sub_cancel]

end

lemma dur_add [Tempo] (i j k) : dur i k = dur j k + dur i j := by unfold dur; ring

lemma dur_nonneg [Tempo] {i j} (le : j ≤ i) (h : 0 ≤ tick) : 0 ≤ dur i j :=
  mul_nonneg h (sub_nonneg.mpr (Int.cast_le.mpr le))

lemma dur_self [Tempo] (i) : dur i i = 0 := by simp [dur]

lemma dur_flip [Tempo] (i j) : dur i j = -dur j i := by unfold dur; ring

lemma dur_time [Tempo] (i j) : dur i j = sigma * (time i - time j) := by
  unfold dur tick Yard.time; ring

variable [Request] [Design]

section
variable [Moment] [Tempo]

/-- Growth and log-energy bounds in a given orientation.
Rates against signed future duration. -/
structure Segment (g : Metric) (f : Current) (i j : ℤ) (gr er : ℝ) : Prop where
  growth : Growth g f i j (dur i j * gr)
  log (p) : p ≠ 0 → gain g i j p ≤ dur i j * er

variable {g : Metric} {T : ℝ} {f : Current} {i j k : ℤ} {gr er : ℝ}

lemma segment_self (h : Valid g T) : Segment g f i i gr er where
  growth := by rw [dur_self, zero_mul]; exact growth_self h
  log _ hp := by rw [h.gain_self i hp, dur_self, zero_mul]

lemma Segment.comp (s : Segment g f i j gr er) (t : Segment g f j k gr er)
    (h : Valid g T) (hi : Fits T i) (hj : Fits T j) (hk : Fits T k) :
    Segment g f i k gr er where
  growth := by rw [dur_add i j k, add_mul]; exact s.growth.comp t.growth h hi hj hk
  log p hp := by
    rw [dur_add i j k, add_mul, h.gain_add hi hj hk hp]
    exact add_le_add (t.log _ (h.ne i j hp)) (s.log p hp)

/-- Estimates on all segments. -/
structure Travel (g : Metric) (f : Current) (T : ℝ) : Prop extends Valid g T where
  tick_pos : 0 < tick
  future {i j : ℤ} : Fits T i → Fits T j → j ≤ i → Segment g f i j horizon⁻¹ (c 160)
  past {i j : ℤ} : Fits T i → Fits T j → i ≤ j → Segment g f i j (-(c 160:ℝ)) 1.001

lemma Travel.lower (h : Travel g f T)
    (hi : Fits T i) (hj : Fits T j) (le : j ≤ i) {p} (hp : p ≠ 0) :
    dur i j * 1.001 ≤ gain g i j p := by
  have e := h.gain_add hi hj hi hp
  rw [h.gain_self i hp] at e
  have b := (h.past hj hi le).log _ (h.ne i j hp)
  rw [dur_flip] at b
  linarith only [e, b]

private def pair (g : Metric) (f : Current) (i j : ℤ) :=
  Segment g f i j (-(c 160:ℝ)) 1.001 ∧ Segment g f j i horizon⁻¹ (c 160)

private theorem travel (h : Valid g T) (pos : 0 < tick)
    (s : ∀ i, Fits T i → Fits T (i+1) → pair g f i (i+1)) : Travel g f T := by
  suffices a : ∀ i j, Fits T i → Fits T j → i ≤ j → pair g f i j from
    ⟨h, pos, fun hi hj le => (a _ _ hj hi le).2, fun hi hj le => (a _ _ hi hj le).1⟩
  intro i j hi hj le
  induction j, le using Int.leInduction with
  | base => exact ⟨segment_self h, segment_self h⟩
  | succ j le ih =>
    have m := between hi hj le (by omega)
    have b := s _ m hj
    exact ⟨(ih m).1.comp b.1 h hi m hj, b.2.comp (ih m).2 h hj m hi⟩

end

section
variable [Scene] [Rudder] [Book] [Clearance] [RudderOK] [Sparse] [Pace] [PaceOK] [AstroSize]

namespace Trial

variable {g : Hy Metric} {T : Hy ℝ} (h : Trial g T)
include h

private lemma seg {i j : Hy ℤ} (s : Ev (Step T i j)) :
    Ev ((j ≤ i → Segment g Rudder.now i j horizon⁻¹ (c 160)) ∧
      (i ≤ j → Segment g Rudder.now i j (-(c 160:ℝ)) 1.001)) := by
  have e : Ev (∀ p, p ≠ 0 → gain g i j p ≤
      max (dur i j * (c 160:ℝ)) (dur i j * 1.001)) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun ne => ?_
    have hp : Shell (dir p) := by aprice [ne.mono rad_dir]
    filter_upwards [h.valid, ne, h.step_energy s hp] with _ v ne a
    rw [← v.gain_dir i j ne]; exact a
  have b : Ev (1.001 ≤ (c 160:ℝ) ∧ -(c 160:ℝ) ≤ horizon⁻¹) := by price []
  filter_upwards [tick_size.2, b, e, h.step_growth s] with _ p b e d
  constructor
  · intro le
    have a := dur_nonneg le p.le
    rw [max_eq_left (mul_le_mul_of_nonneg_left b.1 a)] at e
    rw [max_eq_left (mul_le_mul_of_nonneg_left b.2 a)] at d
    exact ⟨d, e⟩
  · intro le
    have a : dur i j ≤ 0 := by rw [dur_flip]; exact neg_nonpos.mpr (dur_nonneg le p.le)
    rw [max_eq_right (mul_le_mul_of_nonpos_left b.1 a)] at e
    rw [max_eq_right (mul_le_mul_of_nonpos_left b.2 a)] at d
    exact ⟨d, e⟩

lemma path : Ev (Travel g Rudder.now T) := by
  have a : Ev (∀ i, Fits T i → Fits T (i+1) → pair g Rudder.now i (i+1)) := by
    refine ev_forall.mpr fun i => ev_imp.mpr fun p => ev_imp.mpr fun q => ?_
    have s : Ev (Step T i (i+1)) := (p.and q).mono fun a => ⟨a.1, a.2, .inl rfl⟩
    filter_upwards [h.seg s, h.seg (s.mono Step.symm)] with _ b c
    exact ⟨b.2 (by omega), c.1 (by omega)⟩
  filter_upwards [h.valid, tick_size.2, a] with _ v p s using travel v p s

end Trial

end

/-! ## Output rate estimates -/

lemma save [Scene] {α : Type*} [Nonempty α] (p : Hy (α → Prop)) (f g : Hy (α → ℝ))
    (h : ∀ x : Hy α, Ev (p x) → f x ≲[fee] g x) :
    ∃ a : ℝ, Ev (∀ x, p x → f x ≤ d ^ (-a) * |g x|) := by
  obtain ⟨C, ⟨a, t⟩, _, w⟩ := fee.uniform p f g h
  refine ⟨a, ?_⟩
  filter_upwards [t, w] with _ t w x hx
  exact ((le_abs_self _).trans (w x hx)).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans t) (abs_nonneg _))

private lemma weight_up [Tempo] {g : Metric} {T x y : ℝ}
    (h : ∃ w, Weight g T x w) (hx : 0 < x) (le : x ≤ y) :
    ∃ w, Weight g T y w := by
  obtain ⟨w, c⟩ := h
  exact ⟨w, {
    lower := fun _ _ => (div_le_div_of_nonneg_left (rad_nonneg _) hx le).trans (c.lower ..)
    upper := fun _ _ => (c.upper ..).trans (mul_le_mul_of_nonneg_left le (rad_nonneg _))
    degree := c.degree
    lip := fun _ _ _ hx hy => (c.lip _ _ _ hx hy).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg _))
    step := c.step
  }⟩

variable [Scene] [Rudder] [Book] [Clearance] [RudderOK] [Sparse] [Pace] [PaceOK] [AstroSize]

theorem Trial.rates {g : Hy Metric} {T : Hy ℝ} (h : Trial g T)
    (w : ∃ a : ℝ, Ev (∃ w, Weight g T (d ^ (-a)) w)) :
    ∃ a : ℝ, 0 < a ∧ Ev (Ray.Rates g T (d ^ (-a))) := by
  obtain ⟨x, w⟩ := w
  obtain ⟨y, b⟩ := save (fun _ => True) (fun p => ‖frame Rudder.now p‖) (fun _ => 1)
    (fun p _ => (frame_cost p).2)
  obtain ⟨z, e⟩ := save (fun p : V 3 × V 3 => InBand p.1 ∧ InBand p.2)
    (fun p => ‖frame Rudder.now p.1 - frame Rudder.now p.2‖) (fun p => ‖p.1 - p.2‖)
    (fun p a => frame_probe.lip (by aprice [a]) (by aprice [a]))
  let a := max 1 (max x (max y z))
  refine ⟨a, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  simp only [abs_one, mul_one] at b
  simp only [abs_norm] at e
  have r : Ev (tick*horizon⁻¹ ≤ 2*(tick / (c 9:ℝ)) ∧
      -tick * -(c 160:ℝ) ≤ 2 * (tick * (c 160:ℝ))) := by price [tick_size]
  filter_upwards [w, b, e, h.path, r] with _ w b e t r
  have inc {p} (hp : p ≤ a) : d ^ (-p) ≤ d ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (neg_le_neg hp)
  have one : 1 ≤ d ^ (-a) := by simpa using inc (zero_le_one.trans (le_max_left ..))
  refine {
    toReturns := t.toReturns
    has_weight := weight_up w (Real.rpow_pos_of_pos d_pos _) (inc (by simp [a]))
    has_frame := ⟨frame Rudder.now, {
      symm := frame_symm _
      degree := fun _ _ ha => frame_scale _ _ ha
      upper := fun p => (b p trivial).trans (inc (by simp [a]))
      lower := fun p v => (div_le_self (sq_nonneg _) one).trans
        (by rw [frame_bil]; exact le_add_of_nonneg_right (sq_nonneg _))
      lip := fun p q hp hq => (e (p, q) ⟨hp, hq⟩).trans
        (mul_le_mul_of_nonneg_right (inc (by simp [a])) (norm_nonneg _))
      future := fun j hj hk => (t.future hk hj (by omega)).growth.tilt
        (by rw [dur_future]; exact r.1) t.toValid
      past := fun j hj hk => (t.past hj hk (by omega)).growth.tilt
        (by rw [dur_past]; exact r.2) t.toValid
    }⟩
    energy := ?_
    energy_rev := ?_
  }
  · intro j k hj hk le p hp
    rw [t.gain_rad j k hp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (((t.past hj hk le).log p hp).trans_eq (by rw [dur_time]; ring))) (rad_nonneg _)
  · intro j k hj hk le p hp
    rw [t.gain_rad j k hp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (((t.future hj hk le).log p hp).trans_eq (by rw [dur_time]; ring))) (rad_nonneg _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Astro
