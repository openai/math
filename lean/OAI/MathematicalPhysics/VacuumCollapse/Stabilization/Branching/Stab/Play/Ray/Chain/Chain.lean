module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.Jordan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeStation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wedge.LocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Algebra of the Jordan lift

We control growth along the time axis of a chain for the deck operator.
On such chains we also construct a right inverse using rising binomials,
losing polynomial factors. We arrange zero Cauchy data at time 0.

This implements the first part of the construction for `JordanAPI`
(Hh3.1, Hj5.2):

* Package input in `Chain`. Its members have high wedge regularity
  (`sounded`), since the weaker seam bound at middle order follows
  formally by the recurrence.
* Initial lift (remainder `u`, slots `q`), with amplitude loosened from
  `small` to `big`. Extend the field smoothly (`star`) from below the
  lower barrier, determining the smooth jets we want to repair.
* Repair in smooth jets (`Patch`: corrections to the field and slots).
  Add the cusp to get the provisional field `Patch.W`.
* This field has exactly the desired deck defect and is also as desired
  in lower jets. Its wave error has very high weight. To make this error
  actually smooth we still need the indicial correction.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

structure Chain [Engine] [Gear.Climate] [Tracks] (θ : Turf) where
  s : Show θ
  M : Mold
  z : ℂ
  x : ℕ → Cx (Song θ)
  strong : Strong s.toTake
  vocal : Vocal s s.toTake M
  heavy : Heavy s.toTake z
  chain : JordanChain s.toTake z x

namespace Chain
open scoped SmoothBranching.RealArith SmoothBranching.Ultra.UPar

section Basic

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)
abbrev τ := d.s.toTake

include d

lemma on : d.τ.On := d.vocal.base_on
lemma valid : θ.Valid := d.vocal.valid
lemma off : d.τ.k = 0 := ev_const.mp d.vocal.off

lemma Ppos : 0 < d.τ.P := one_pos.trans_le d.on.one

lemma weights : d.τ.rates.Weights := d.on.aligned.valid.weights

lemma zpos : 0 < ‖d.z‖ := (Real.exp_pos _).trans_le d.heavy

lemma nz : d.z ≠ 0 := norm_pos_iff.mp d.zpos

def ν := Real.log ‖d.z‖ / d.τ.P
def δ := 0.02 * d.τ.rates.κ

lemma κpos : 0 < d.τ.rates.κ := d.weights.κ_pos

lemma δpos : 0 < d.δ := mul_pos (by norm_num) d.κpos

def amp (a t : ℝ) := Real.exp (d.ν * t + a * |t|)

def small := d.amp d.δ
def big := d.amp (2 * d.δ)

end Basic

section Breath

lemma bmax {x y z : Hy ℝ} (a : x ≲ z) (b : y ≲ z) : max x y ≲ z := by
  by_cases h : Ev (x ≤ y)
  · exact .trans (.of_ev_eq (h.mono max_eq_right)) b
  · exact .trans (.of_ev_eq ((ev_not.mpr h).mono fun h =>
      max_eq_left (not_le.mp h).le)) a

lemma max_breath {κ u v : ℝ} (hu : -(0.1 * κ) ≤ u) (hv : -(0.1 * κ) ≤ v) :
    Breath κ (fun t => max (Real.exp (u * t)) (Real.exp (v * t))) := by
  have a := Breath.exp (.const _) (.of_forall hu)
  have b := Breath.exp (.const _) (.of_forall hv)
  let A (t : ℝ) := max (Real.exp (u * t)) (Real.exp (v * t))
  have au (t : Hy ℝ) : Real.exp (u * t) ≲ A t :=
    .of_le (.of_forall (Real.exp_pos _).le) (.of_forall (le_max_left ..))
  have av (t : Hy ℝ) : Real.exp (v * t) ≲ A t :=
    .of_le (.of_forall (Real.exp_pos _).le) (.of_forall (le_max_right ..))
  refine ⟨⟨.of_forall fun t => (Real.exp_pos _).trans_le (le_max_left ..),
      .of_forall ?_, fun s t h => ?_⟩, fun s t h => ?_⟩
  · exact (ev_const.mp a.cont).max (ev_const.mp b.cont)
  · exact bmax ((a.ratio _ _ h).trans (au _)) ((b.ratio _ _ h).trans (av _))
  · exact bmax ((a.past _ _ h).trans ((au _).mul .rfl))
      ((b.past _ _ h).trans ((av _).mul .rfl))

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)
include d

lemma α_pow : θ.α ^ 7 ≤ 0.06 := by
  upar at d.valid.tower

lemma amp_breath {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * d.δ) :
    Breath d.τ.rates.κ (d.amp a) := by
  have hb : -(θ.α ^ 7) * d.τ.rates.κ ≤ d.ν :=
    (le_div_iff₀ d.Ppos).mpr ((Real.le_log_iff_exp_le d.zpos).mpr d.heavy)
  have h : -(0.1 * d.τ.rates.κ) ≤ d.ν - a := by
    unfold δ at ha'
    have hm : θ.α ^ 7 * d.τ.rates.κ ≤ 0.06 * d.τ.rates.κ :=
      mul_le_mul_of_nonneg_right d.α_pow d.κpos.le
    linarith only [hb, ha', hm]
  have e : d.amp a = fun t =>
      max (Real.exp ((d.ν + a) * t)) (Real.exp ((d.ν - a) * t)) := by
    funext t
    unfold amp
    rcases le_total 0 t with g | g
    · rw [abs_of_nonneg g, max_eq_left, add_mul]
      exact Real.exp_le_exp.mpr (by rarith [ha * g])
    · rw [abs_of_nonpos g, max_eq_right, sub_mul, mul_neg, sub_eq_add_neg]
      exact Real.exp_le_exp.mpr (by rarith [ha * g])
  rw [e]
  exact max_breath (by rarith [h, ha]) h

lemma small_breath : Breath d.τ.rates.κ d.small :=
  d.amp_breath d.δpos.le (by rarith [d.δpos])
lemma big_breath : Breath d.τ.rates.κ d.big :=
  d.amp_breath (by rarith [d.δpos]) le_rfl

end Breath

/-! ## The seam estimate -/

section Geometric

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}

lemma probe (hp : p.Valid) (f : Cx E) (hf : ∀ w, p.mem (f w)) :
    ∃ C : ℝ, ∀ w, p (f w) (C * ‖w‖) := by
  obtain ⟨a,ha⟩ := hf 1
  obtain ⟨b,hb⟩ := hf (-Complex.I)
  refine ⟨a+b, fun w => ?_⟩
  rw [Cx.formula]
  refine hp.mono (hp.sub (hp.smul _ ha) (hp.smul _ hb)) ?_
  rarith [Complex.abs_re_le_norm w * hp.nonneg ha,
    Complex.abs_im_le_norm w * hp.nonneg hb]

lemma geometric (hp : p.Valid) {δ : ℝ} (hδ : 0 < δ)
    (f : ℤ → ℂ → E) {B K : ℝ} (hb : ∀ w, p (f 0 w) (B * ‖w‖))
    (hs : ∀ j w, p (f (j+1) w - f j w) (K * Real.exp (δ * |(j : ℝ)|) * ‖w‖)) :
    ∃ C : ℝ, ∀ j w, p (f j w) (C * Real.exp (δ * |(j : ℝ)|) * ‖w‖) := by
  let C := max B (K / (1 - Real.exp (-δ)))
  have hK : 0 ≤ K := by simpa using hp.nonneg (hs 0 1)
  have h : K ≤ C * (1 - Real.exp (-δ)) :=
    (div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ)))).mp
      (le_max_right ..)
  let X (j : ℤ) := Real.exp (δ * |(j : ℝ)|)
  refine ⟨C, fun j w => ?_⟩
  have step (j k i : ℤ) (e : |(j : ℝ)| + 1 = |(k : ℝ)|) (e' : i = j ∨ i = k) :
      C * X j * ‖w‖ + K * X i * ‖w‖ ≤ C * X k * ‖w‖ := by
    have hi : X i ≤ X k := by
      rcases e' with rfl | rfl
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rarith [e]) hδ.le)
      · exact le_rfl
    have eX : X j = Real.exp (-δ) * X k := by
      unfold X
      rw [← Real.exp_add, ← e]
      congr 1; ring
    have hx : 0 ≤ X k := (Real.exp_pos _).le
    rw [eX, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by rarith [hK * hi, h * hx]) (norm_nonneg w)
  induction j using Int.induction_on with
  | zero =>
    simpa using hp.mono (hb w)
      (mul_le_mul_of_nonneg_right (show B ≤ C from le_max_left ..) (norm_nonneg w))
  | succ n ih =>
    have h := hp.add ih (hs n w)
    rw [add_sub_cancel] at h
    refine hp.mono h (step _ _ _ ?_ (.inl rfl))
    push_cast
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  | pred n ih =>
    have h := hp.sub ih (hs (-↑n-1) w)
    rw [sub_add_cancel, sub_sub_cancel] at h
    refine hp.mono h (step _ _ _ ?_ (.inr rfl))
    push_cast
    rw [← neg_add', abs_neg, abs_neg, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]

end Geometric

section Seam

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)

def N := d.chain.finite.choose

lemma stop : d.x d.N = 0 := d.chain.finite.choose_spec

def level (n : ℕ) (j : ℤ) (w : ℂ) :=
  d.τ.slice 0 (Song.shift d.τ.P j (d.x n (w / d.z ^ j)))

lemma level_step (n j w) :
    d.level n (j+1) w - d.level n j w = d.level (n+1) j (w / d.z) := by
  have e : w / d.z ^ (j+1) = w / d.z / d.z ^ j := by
    rw [zpow_add₀ d.nz, zpow_one, mul_comm, div_mul_eq_div_div]
  have e' : w / d.z / d.z ^ j * d.z = w / d.z ^ j := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ d.nz]
  unfold level
  rw [← map_sub, ← Song.shift_shift, ← map_sub, e, ← d.chain.step, e']

lemma stopped {n : ℕ} (hn : d.N ≤ n) : d.x n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact d.stop
  | succ _ _ ih =>
    refine DFunLike.ext _ _ fun w => ?_
    rw [← d.chain.step, ih]
    simp

lemma level_bound [StateAPI] (n : ℕ) :
    ∃ C : ℝ, ∀ j w, stGauge θ θ.mid (d.level n j w)
      (C * Real.exp (d.δ * d.τ.P * |(j : ℝ)|) * ‖w‖) := by
  have hp : (stGauge θ θ.mid).Valid := StateAPI.st_valid
  induction n using (measure (fun n => d.N - n)).wf.induction with
  | h n ih =>
    rcases le_or_gt d.N n with hn | hn
    · exact ⟨0, fun j w => by simpa [level, d.stopped hn] using hp.zero⟩
    obtain ⟨C,hC⟩ := ih (n+1) (show d.N - (n+1) < d.N - n by omega)
    obtain ⟨B,hB⟩ := probe hp (Cx.map (d.τ.slice 0) (d.x n))
      (fun w => (d.chain.plays n w).2)
    refine geometric hp (mul_pos d.δpos d.Ppos) _ (B := B) (K := C / ‖d.z‖) ?_ ?_
    · intro w; simp only [level, zpow_zero, div_one, Song.shift_zero]; exact hB w
    · intro j w
      rw [d.level_step]
      refine hp.mono (hC _ _) (le_of_eq ?_)
      rw [norm_div]; ring

lemma force (n w) : (d.x n w).force = 0 :=
  congrArg Drive.force (d.chain.drive n w)
lemma tape (n w) : (d.x n w).tape = 0 :=
  congrArg Drive.tape (d.chain.drive n w)
lemma rates (n w) : (d.x n w).rates = 0 :=
  congrArg Drive.rates (d.chain.drive n w)

lemma input [StateAPI] (n w) :
    WInput .base d.τ d.M.lo (d.x n w) d.small := by
  refine .of_zero_force d.small_breath (.of_forall (d.chain.plays n w).1)
    (fun j => ?_) (.of_forall (d.force n w)) (fun t => ?_) ?_
  · obtain ⟨C,hC⟩ := d.level_bound n
    refine ⟨C * ‖w‖ * d.small (j * d.τ.P), ?_, ?_⟩
    · filter_upwards with i
      have h := hC j (w * d.z ^ j)
      unfold level at h
      rw [mul_div_cancel_right₀ _ (zpow_ne_zero _ d.nz),
        norm_mul, echo_exp d.nz d.Ppos.ne'] at h
      unfold small amp ν
      rw [abs_mul, abs_of_pos d.Ppos,
        show d.δ * (|(j : ℝ)| * d.τ.P) = d.δ * d.τ.P * |(j : ℝ)| by ring, Real.exp_add]
      exact StateAPI.st_valid.mono h (le_of_eq (by ring))
    · exact (Budget.Bound.const (C * ‖w‖)).mul_left .rfl
  · simp only [d.rates, norm_zero]
    exact .zero
  · rw [d.tape]
    exact .zero

lemma sounded [StateAPI] [RegularityAPI] (n w) :
    Sounds .base d.τ d.M d.small θ.underfoot (d.x n w).u
      (songCusp d.τ (d.x n w)) (d.x n w).slots :=
  d.vocal.sounds_song (d.input n w)

end Seam

/-! ## Right inverse for chains -/

def rise : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, s => rise n s * (s + n) / (n + 1)

lemma rise_aux (s : ℝ) (n : ℕ) :
    s * rise n (s+1) = rise n s * (s+n) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise, rise, ← mul_div_assoc, ← mul_assoc, ih,
      div_mul_eq_mul_div]
    push_cast; ring

lemma rise_add_one (s : ℝ) (n : ℕ) :
    rise (n+1) (s+1) - rise (n+1) s = rise n (s+1) := by
  rw [rise, rise, ← sub_div, div_eq_iff (by positivity), ← rise_aux s n]
  ring

def wave (P t : ℝ) := Real.sin (t * (2 * Real.pi / P)) / (2 * Real.pi)
def saw (P t : ℝ) := t * P⁻¹ - wave P t

lemma wave_periodic {P : ℝ} (h : 0 < P) : Function.Periodic (wave P) P := by
  intro t
  unfold wave
  rw [add_mul, mul_div_cancel₀ _ h.ne', Real.sin_add_two_pi]

lemma saw_step {P : ℝ} (h : 0 < P) (t : ℝ) : saw P (t+P) = saw P t + 1 := by
  unfold saw
  rw [add_mul, mul_inv_cancel₀ h.ne', wave_periodic h]
  ring

lemma saw_deriv (P : ℝ) : HasDerivAt (saw P) 0 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  convert! (h.mul_const P⁻¹).sub
    ((h.mul_const (2 * Real.pi / P)).sin.div_const (2 * Real.pi)) using 1
  rw [zero_mul, Real.cos_zero, one_mul, one_mul, one_mul,
    div_eq_mul_inv (2 * Real.pi), mul_div_cancel_left₀ _ (by positivity), sub_self]

lemma rise_zero (P : ℝ) (n : ℕ) : rise (n+1) (saw P 0) = 0 := by
  have h : saw P 0 = 0 := by simp [saw, wave]
  rw [rise, ← rise_aux, h, zero_mul, zero_div]

lemma rise_deriv (P : ℝ) (n : ℕ) :
    HasDerivAt (rise n ∘ saw P) 0 0 := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [Function.comp_def, rise]
    simpa using (ih.mul ((saw_deriv P).add_const (n : ℝ))).div_const (n+1 : ℝ)

section Lift
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def scale (f : ℝ → ℝ) : (ℝ → E) →ₗ[ℝ] ℝ → E where
  toFun g t := f t • g t
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

variable (P : ℝ) (z : ℂ) (x : ℕ → Cx (ℝ → E))

def lift : ℕ → Cx (ℝ → E)
  | 0 => 0
  | n+1 => lift n + Cx.map (scale (rise (n+1) ∘ saw P))
      ((-((-z)⁻¹^(n+1))) • x n)

lemma lift_succ (n : ℕ) (w : ℂ) :
    lift P z x (n+1) w = lift P z x n w +
      scale (rise (n+1) ∘ saw P) (x n (w * -((-z)⁻¹^(n+1)))) := by
  rw [lift]
  rfl

variable {P z x}

lemma lift_step (hP : 0 < P) (hz : z ≠ 0)
    (hx : ∀ n w, defect P z (x n) w = x (n+1) w) (w t) (n : ℕ) :
    lift P z x n w (t+P) - lift P z x n (w*z) t =
      x 0 w t - rise n (saw P t + 1) • x n (w * (-z)⁻¹^n) t := by
  induction n with
  | zero => simp [lift, rise]
  | succ n ih =>
    rw [lift_succ, lift_succ, Pi.add_apply, Pi.add_apply, add_sub_add_comm, ih]
    have hs (g : ℝ → E) (s) : scale (rise (n+1) ∘ saw P) g s =
        rise (n+1) (saw P s) • g s := rfl
    have hh (v) : x n v (t+P) = x (n+1) v t + x n (v*z) t :=
      sub_eq_iff_eq_add.mp (congrFun (hx n v) t)
    have he : w * -((-z)⁻¹^(n+1)) * z = w * (-z)⁻¹^n := by
      rw [pow_succ, ← mul_neg, inv_neg, neg_neg, ← mul_assoc, inv_mul_cancel_right₀ hz]
    rw [hs, hs, saw_step hP, hh, he, mul_right_comm w z, he, mul_neg, map_neg,
      Pi.neg_apply, smul_add, smul_neg, ← rise_add_one, sub_smul]
    abel

lemma defect_lift (hP : 0 < P) (hz : z ≠ 0)
    (hx : ∀ n w, defect P z (x n) w = x (n+1) w)
    {n} (he : x n = 0) (w) : defect P z (lift P z x n) w = x 0 w := by
  funext t
  unfold defect
  rw [lift_step hP hz hx, he]
  simp

end Lift

/-! ## Jet bounds using periodicity -/

section Periodic

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : Hy G} {t : Hy ℝ}

omit [NormedSpace ℝ G] in
lemma normAdd {a b : Hy G} (h : ‖a‖ ≲ 1) (g : ‖b‖ ≲ 1) : ‖a + b‖ ≲ 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (h.add g)

lemma recenter {P : ℝ} (hp : 0 < P) (e : G) (hx : ‖x - t • e‖ ≲ 1) :
    ∃ j : Hy ℤ, t - j * P ≲ 1 ∧ ‖-(j • (P • e)) + x‖ ≲ 1 := by
  obtain ⟨j,hj⟩ : ∃ j : Hy ℤ, Ev (t - j * P ∈ Ico 0 P) :=
    ev_exists.mp (by
      filter_upwards with i
      simpa only [zero_add, zsmul_eq_mul] using (existsUnique_sub_zsmul_mem_Ico hp t 0).exists)
  have hb : t - j * P ≲ 1 :=
    .trans (.of_le (hj.mono fun h => h.1) (hj.mono fun h => h.2.le)) (.const P)
  have he : ‖(t - j * P) • e‖ ≲ 1 := by
    simpa [norm_smul, mul_comm] using hb.abs.const_mul ‖e‖
  refine ⟨j,hb, .trans (.of_ev_eq (.of_forall ?_)) (normAdd he hx)⟩
  intro i
  rw [sub_smul, mul_smul, Int.cast_smul_eq_zsmul]
  congr 1; abel

lemma center_real (t : Hy ℝ) : ‖t - t • (1 : ℝ)‖ ≲ 1 := by
  simp only [smul_eq_mul, mul_one, sub_self, norm_zero]; exact .zero

variable [ProperSpace G]

lemma limited {f : G → E} (hf : ContDiff ℝ ∞ f) (hx : ‖x‖ ≲ 1) :
    AllJetAt .base 1 f x := by
  obtain ⟨R,_,hr⟩ := hx
  apply AllJetAt.of_compact (isCompact_closedBall (0 : G) R) (fun _ _ => hf.contDiffAt)
  simpa using hr

lemma periodic {P : ℝ} (hp : 0 < P) (e : G) {f : G → E} (hf : ContDiff ℝ ∞ f)
    (he : Function.Periodic f (P • e)) (hx : ‖x - t • e‖ ≲ 1) :
    AllJetAt .base 1 f x := by
  obtain ⟨j,_,h⟩ := recenter hp e hx
  refine ((limited hf h).comp_add_left _).congr ?_
  filter_upwards with i
  exact .of_forall fun y => by dsimp only; rw [add_comm, (he.zsmul j).neg]

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)

lemma twisted (e : G) {f : Cx (G → E)} (hf : ∀ w, ContDiff ℝ ∞ (f w))
    (he : f.Twist (d.τ.P • e) d.z) (hx : ‖x - t • e‖ ≲ 1) (w : ℂ) :
    AllJetAt .base (d.big t) (f w) x := by
  obtain ⟨j,hj,h⟩ := recenter d.Ppos e hx
  let v : Hy ℂ := w * d.z ^ j
  have hz : ‖d.z ^ j‖ ≲ d.big (j * d.τ.P) := by
    apply Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards with i
    rw [echo_exp d.nz d.Ppos.ne']
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num) d.δpos.le) (abs_nonneg _)))
  have hv : ‖v‖ ≲[Budget.base] d.big t := by
    simp only [v,norm_mul]
    exact Budget.base.of_bound ((hz.trans (d.big_breath.ratio _ _
      (by simpa only [neg_sub] using hj.neg))).const_mul _)
  have hr : v.re ≲[Budget.base] d.big t :=
    .trans (.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _)))) hv
  have hi : v.im ≲[Budget.base] d.big t :=
    .trans (.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans (le_abs_self _)))) hv
  have h := ((limited (hf 1) h).const_smul hr).sub
    ((limited (hf (-Complex.I)) h).const_smul hi)
  simp only [mul_one] at h
  refine (h.comp_add_left _).congr ?_
  filter_upwards with i
  apply Eventually.of_forall
  intro y
  let y' := -(j • d.τ.P • e) + y
  have hh : f w y = f v y' := by
    simpa [y'] using he.zsmul j w y'
  exact hh.trans (congrFun (Cx.formula _ _) _)

end Periodic

section Coefficient

def loss (a t : ℝ) := Real.exp (a * |t|)

lemma one_loss {a : ℝ} (ha : 0 < a) (t : Hy ℝ) :
    1 ≲[Budget.base] loss a t :=
  .of_le (.of_forall zero_le_one)
    (.of_forall (Real.one_le_exp_iff.mpr (mul_nonneg ha.le (abs_nonneg _))))

lemma time_loss {a : ℝ} (ha : 0 < a) (t : Hy ℝ) :
    ‖t‖ ≲[Budget.base] loss a t := by
  apply Budget.base.of_bound
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _), ← div_eq_inv_mul, Real.norm_eq_abs,
    le_div_iff₀ ha, mul_comm]
  exact (le_add_of_nonneg_right zero_le_one).trans
    ((Real.add_one_le_exp _).trans (le_abs_self _))

lemma saw_jet {P a : ℝ} (hp : 0 < P) (ha : 0 < a) (t : Hy ℝ) :
    AllJetAt .base (loss a t) (saw P) t := by
  have h : AllJetAt .base 1 (wave P) t :=
    periodic hp 1 (by unfold wave; fun_prop)
      (by simpa using wave_periodic hp) (center_real t)
  have g : AllJetAt .base (loss a t) (fun x => x) t :=
    AllJetAt.of_clm (L := ContinuousLinearMap.id ℝ ℝ)
      ((Budget.Bound.const _).trans (one_loss ha t)) (time_loss ha t)
  refine AllJetAt.sub ?_ (h.mono (one_loss ha t))
  simpa using g.mul (.const (.const ‖P⁻¹‖))

lemma rise_jet {P : ℝ} (hp : 0 < P) (t : Hy ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    AllJetAt .base (loss a t) (rise n ∘ saw P) t := by
  induction n generalizing a with
  | zero => exact .const ((Budget.Bound.const _).trans (one_loss ha t))
  | succ n ih =>
    have hh := half_pos ha
    have g := (saw_jet hp hh t).add
      (.const ((Budget.Bound.const ‖(n : ℝ)‖).trans (one_loss hh t)))
    have h := ((ih hh).mul g).mul (.const (.const ‖(n + 1 : ℝ)⁻¹‖))
    simpa only [Function.comp_def, rise, div_eq_mul_inv, mul_one, loss,
      ← Real.exp_add, ← add_mul, show (a+a)*2⁻¹ = a by ring] using h

end Coefficient

variable [Engine] [Gear.Climate] [Tracks] {θ : Turf} (d : Chain θ)
local notation "F" => Ground (Ten ℝ)
local notation "Q" => ℝ → Slots θ

def coeff (n : ℕ) := rise (n+1) ∘ saw d.τ.P

lemma coeff_jet (n) (t : Hy ℝ) :
    AllJetAt .base (loss d.δ t) (d.coeff n) t :=
  rise_jet d.Ppos t d.δpos _

lemma loss_small : (fun t => loss d.δ t * d.small t) = d.big := by
  unfold loss small big amp
  funext t
  rw [← Real.exp_add]
  congr 1; ring

def qs (n : ℕ) : Cx Q := Cx.map (Body.slots.comp Song.body) (d.x n)

def q : Cx Q := lift d.τ.P d.z d.qs d.N

lemma defect_q (w) : defect d.τ.P d.z d.q w = (d.x 0 w).slots := by
  refine defect_lift (x := d.qs) d.Ppos d.nz (fun n w => ?_) ?_ w
  · funext t
    have h := congrArg (fun x => x.slots t) (d.chain.step n w)
    change (d.x n w).slots (t + ((1 : ℤ):ℝ) * d.s.P) - _ = _ at h
    rw [Int.cast_one, one_mul] at h
    exact h
  · simp [qs,d.stop]

lemma qjet [StateAPI] [RegularityAPI] (w) (t : Hy ℝ) :
    AllJetAt .base (d.big t) (d.q w) t := by
  unfold q
  induction d.N with
  | zero => rw [lift]; exact .zero
  | succ n ih =>
    rw [lift_succ]
    refine ih.add ?_
    rw [← d.loss_small]
    exact (d.coeff_jet n t).smul ((d.sounded n _).slots t)

lemma slots_cd {q : Q} (h : ∀ t : Hy ℝ, AllJetAt .base (d.big t) q t) :
    ContDiff ℝ ∞ q :=
  contDiff_iff_contDiffAt.mpr fun t => contDiffAt_infty.mpr fun k => ev_const.mp (h t k).cd

/-! ## Canonical fields -/

abbrev k (_ : Chain θ) := θ.xt / 100

structure Canon (u : F) : Prop where
  smooth : u.Class d.k univ
  per : u.Per univ
  fits : Ha.shopI.FitsOn univ u

lemma one_le : 1 ≤ d.k := by unfold k Turf.xt; upar at d.valid.tower

lemma smooth_class {u : F} (h : ContDiff ℝ ∞ u.uncurry) : u.Class d.k univ :=
  fun _ _ _ => (h.of_le (WithTop.coe_le_coe.mpr (le_top (a := (d.k : ℕ∞))))).contDiffAt

lemma canon_soft {u : F} (h : Soft u) : d.Canon u :=
  ⟨d.smooth_class h.smooth,h.per,h.fits⟩

namespace Canon

variable {d} {u v : F}

lemma c1 (h : d.Canon u) : u.Class 1 univ := h.smooth.of_le d.one_le

lemma add (h : d.Canon u) (g : d.Canon v) : d.Canon (u + v) := by
  refine ⟨h.smooth.add g.smooth, fun t ht => (h.per t ht).add (g.per t ht), fun t ht => ?_⟩
  rw [h.c1.dt_add g.c1 ht]
  exact ⟨(h.fits t ht).1.add (g.fits t ht).1, (h.fits t ht).2.add (g.fits t ht).2⟩

lemma sub (h : d.Canon u) (g : d.Canon v) : d.Canon (u - v) := by
  refine ⟨h.smooth.sub g.smooth, fun t ht => (h.per t ht).sub (g.per t ht), fun t ht => ?_⟩
  rw [h.c1.dt_sub g.c1 ht]
  exact ⟨(h.fits t ht).1.sub (g.fits t ht).1, (h.fits t ht).2.sub (g.fits t ht).2⟩

lemma zero : d.Canon 0 := by
  have h : d.Canon d.τ.u :=
    ⟨d.on.smooth.of_le (Nat.div_le_div_left (by decide) (by decide)), d.on.per,d.on.fits⟩
  simpa using h.sub h

lemma coeff (h : d.Canon u) (n) :
    let g : F := scale (d.coeff n) u
    d.Canon g ∧ g.pair 0 = 0 := by
  intro g
  have hc : ContDiff ℝ ∞ (d.coeff n) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      contDiffAt_infty.mpr fun k => ev_const.mp (d.coeff_jet n t k).cd
  have hx : ContDiff ℝ ∞ (fun x : V 4 => d.coeff n (x 0)) :=
    hc.comp (by fun_prop)
  have hg : g.Class d.k univ := fun t ht x =>
    ((hx.of_le (WithTop.coe_le_coe.mpr (le_top (a := (d.k : ℕ∞))))).contDiffAt).smul (h.smooth t ht x)
  have dt (t) : g.dt t = d.coeff n t • u.dt t + deriv (d.coeff n) t • u t := by
    funext x
    exact ((hg.of_le d.one_le).hasDerivAt trivial x).unique
      ((hc.differentiable (by simp) t).hasDerivAt.smul (h.c1.hasDerivAt trivial x))
  refine ⟨⟨hg, fun t ht => (h.per t ht).const_smul _, fun t ht => ?_⟩, ?_⟩
  · rw [dt]
    obtain ⟨h1,h2⟩ := h.fits t ht
    exact ⟨h1.smul _,(h2.smul _).add (h1.smul _)⟩
  · have e : d.coeff n 0 = 0 := rise_zero ..
    have e' : deriv (d.coeff n) 0 = 0 := (rise_deriv ..).deriv
    change (d.coeff n 0 • u 0, g.dt 0) = 0
    rw [dt, e, e', zero_smul, zero_smul, add_zero]
    rfl

end Canon

/-! ## Playing back -/

def inp (u : F) (q : Q) : Input θ := (0,0,u,q)
abbrev play (u : F) (q : Q) := Preview.cusp d.τ (inp u q)

section
omit [Engine] [Gear.Climate] [Tracks]

lemma slice_mem {u : F} {n : ℕ} (h : u.Class (n+1) univ) (p : u.Per univ)
    (t : ℝ) (s s' : ℝ) (hs : s ≤ n + (1 : ℝ)) (hs' : s' ≤ n) :
    (Micro.torGauge (Micro.sob s)).mem (u t) ∧ (Micro.torGauge (Micro.sob s')).mem (u.dt t) := by
  refine ⟨Micro.tor_mem_sob (p t trivial) (h.space trivial) (by simpa),
    Micro.tor_mem_sob ?_ (h.dt.space trivial) hs'⟩
  have hd := (h.of_le (Nat.succ_pos _)).hasDerivAt (mem_univ t)
  intro x z
  refine (hd _).unique ?_
  exact (hd x).congr_of_eventuallyEq (.of_forall fun t => p t trivial x z)

lemma phase {u : F} {n : ℕ} (h : u.Class (n+1) univ) (p : u.Per univ)
    (t : ℝ) {s : ℝ} (hs : s ≤ n + (1 : ℝ)) :
    (Ground.Phase.gauge s).mem (u.pair t) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := slice_mem h p t s (s-1) hs (by rarith [hs])
  exact ⟨max a b, (Micro.torGauge_valid _).mono ha (le_max_left ..),
    (Micro.torGauge_valid _).mono hb (le_max_right ..)⟩

end

lemma compact_canon [Ha.PanelAPI] {u : F} (h : u.Class d.k univ) (p : u.Per univ)
    (hz : ∀ t, ∀ x ∈ Ha.cube, 0.132 < rad x → u t x = 0) : d.Canon u := by
  refine ⟨h,p,fun t ht => ?_⟩
  have hc : u.Class (5+1) univ :=
    h.of_le (by unfold k Turf.xt; upar at d.valid.tower)
  obtain ⟨hm,hn⟩ := slice_mem hc p t 5 5 (by norm_num) (by norm_num)
  refine ⟨⟨Ha.PanelAPI.fitsI hm (hz t), fun _ hh => hh.elim⟩,
    Ha.PanelAPI.fitsI hn (fun x hx hr => ?_), fun _ hh => hh.elim⟩
  exact ((h.of_le d.one_le).hasDerivAt ht x).unique
    ((hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall fun t => hz t x hx hr))

omit [Engine] [Gear.Climate] [Tracks] in
lemma qclass (u : F) {q : Q} (hc : ContDiff ℝ ∞ q) (n : ℕ) :
    (inp u q).QClass n univ :=
  fun _ _ => (hc.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma play_canon [EmitAPI] [Ha.PanelAPI] {u : F} (h : u.Class d.k univ)
    {q : Q} (hc : ContDiff ℝ ∞ q) : d.Canon (d.play u q) := by
  have foot : d.τ.tip.Foot d.τ.cut univ (d.play u q) :=
    (EmitAPI.foot d.valid d.Ppos d.on.reg.toWell _ _ _).2
  refine d.compact_canon ?_ foot.per (fun t x hx hr => foot.small _ trivial _ ?_ (fun he => ?_))
  · have r : Reach θ (d.k+1) 0.001 :=
      ⟨by norm_num, le_rfl, by unfold k Turf.xt; upar at d.valid.tower⟩
    refine (EmitAPI.class_dplay d.valid d.Ppos (.inl r) (.inl (r.mono (Nat.le_succ _)))
      d.on.reg.toWell (d.on.smooth.of_le ?_) (d.on.slots.of_le ?_) h (qclass _ hc _)).1
    · unfold k Turf.xt; upar at d.valid.tower
    · exact Nat.div_le_div_left (by decide) (by decide)
  · have : ‖x‖ ≤ 1/2 := by simpa [Ha.cube] using hx
    exact this.trans (by norm_num)
  · exact (d.on.foot t trivial x he).1.not_ge
      ((show (0.12:ℝ) ≤ 0.132 by norm_num).trans hr.le)

lemma shiftTip : d.τ.tip.shift d.τ.P = d.τ.tip :=
  Prod.ext rfl (Prod.ext (funext d.on.periodic.s)
    (Prod.ext (funext d.on.periodic.u) (funext d.on.periodic.q)))

def inpMap : ((F) × (Q)) →ₗ[ℝ] Input θ where
  toFun v := inp v.1 v.2
  map_add' _ _ := Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
  map_smul' _ _ := Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl)

def playMap : ((F) × (Q)) →ₗ[ℝ] F :=
  ((d.τ.tip.dplay₁ d.τ.cut d.τ.P).flip (fun _ => d.τ.tape)).comp inpMap

lemma played (u q) : d.playMap (u,q) = d.play u q := by
  unfold play Preview.cusp Input.dplay
  rw [map_zero, add_zero]
  rfl

lemma beat [EmitAPI] (u q) :
    d.play (fun t => u (t + d.τ.P)) (fun t => q (t + d.τ.P)) =
      fun t => d.play u q (t + d.τ.P) := by
  obtain ⟨_,hp,hf⟩ := d.on.tape
  funext t
  have h := EmitAPI.dshift (v := inp u q) (t := t) d.valid d.Ppos (fed_const hp hf)
    fed_zero 1 (d.on.reg.toWell.view trivial)
  rw [Int.cast_one, one_mul, d.shiftTip] at h
  exact h

lemma play_step [EmitAPI] (u q u' q') :
    (fun t => d.play u q (t + d.τ.P)) - d.play u' q' =
    d.play ((fun t => u (t + d.τ.P)) - u') ((fun t => q (t + d.τ.P)) - q') := by
  rw [← d.beat, ← d.played, ← d.played, ← d.played, ← map_sub]
  rfl

lemma dcusp (n w) :
    d.τ.dcusp (d.x n w) = d.play (d.x n w).u (d.x n w).slots := by
  rw [Take.dcusp_apply,d.tape]
  have e : (d.x n w).tip = inp (d.x n w).u (d.x n w).slots :=
    Prod.ext (d.rates n w) rfl
  rw [e]

lemma x_step (n w) :
    ((fun t => (d.x n w).u (t + d.τ.P)) - (d.x n (w*d.z)).u = (d.x (n+1) w).u) ∧
    ((fun t => (d.x n w).slots (t + d.τ.P)) - (d.x n (w*d.z)).slots = (d.x (n+1) w).slots) := by
  rw [← d.chain.step]
  conv_lhs => lhs; rw [← one_mul d.τ.P, ← Int.cast_one (R := ℝ)]
  conv_rhs => lhs; rw [← one_mul d.τ.P, ← Int.cast_one (R := ℝ)]
  exact ⟨rfl,rfl⟩

lemma dcusp_step [EmitAPI] (n w) :
    (fun t => d.τ.dcusp (d.x n w) (t+d.τ.P)) - d.τ.dcusp (d.x n (w*d.z)) =
    d.τ.dcusp (d.x (n+1) w) := by
  rw [d.dcusp,d.dcusp,d.dcusp,d.play_step,(d.x_step n w).1,(d.x_step n w).2]

/-! ## Remainder lift -/

lemma tune [LawAPI] (n w) : d.τ.TuneOn true univ (d.x n w) :=
  (d.chain.plays n w).1.tune d.on.toBasic

def rems (n : ℕ) : Cx F := Cx.map d.τ.drem (d.x n)

def u : Cx F := lift d.τ.P d.z d.rems d.N

lemma defect_u [EmitAPI] (w) :
    defect d.τ.P d.z d.u w = d.τ.drem (d.x 0 w) := by
  refine defect_lift (x := d.rems) d.Ppos d.nz (fun n w => ?_) ?_ w
  · change ((fun t => (d.x n w).u (t+d.τ.P)) - (fun t => d.τ.dcusp (d.x n w) (t+d.τ.P))) -
      ((d.x n (w*d.z)).u - d.τ.dcusp (d.x n (w*d.z))) = _
    rw [sub_sub_sub_comm,(d.x_step n w).1,d.dcusp_step]
    rfl
  · simp [rems,d.stop]

lemma xu_canon [LawAPI] (n w) : d.Canon (d.x n w).u :=
  ⟨(d.tune n w).smooth, (d.tune n w).per, (d.tune n w).fits⟩

section
variable [StateAPI] [RegularityAPI] [EmitAPI] [LawAPI] [Ha.PanelAPI]

lemma rems_canon (n w) : d.Canon (d.rems n w) := by
  refine (d.xu_canon n w).sub (v := d.τ.dcusp (d.x n w)) ?_
  rw [d.dcusp]
  exact d.play_canon (d.xu_canon n w).smooth (d.sounded n w).smooth_slots

lemma rest (w) : d.Canon (d.u w) ∧ (d.u w).pair 0 = 0 := by
  unfold u
  induction d.N with
  | zero => rw [lift]; exact ⟨.zero,Ground.pair_zero _⟩
  | succ n ih =>
    rw [lift_succ]
    obtain ⟨h1,h2⟩ := ih
    obtain ⟨g1,g2⟩ := (d.rems_canon n (w * -((-d.z)⁻¹^(n+1)))).coeff n
    refine ⟨h1.add g1, (h1.c1.pair_add g1.c1 trivial).trans ?_⟩
    rw [h2,g2,add_zero]

end

abbrev S := d.M.core d.τ.view 2
abbrev D := d.M.D d.τ.view 2 2
abbrev X := Frame.chart d.τ.frame

abbrev pull (f : F) := f.uncurry ∘ d.X

abbrev High (_ : Chain θ) : ℝ := θ.prominence
abbrev Low (_ : Chain θ) : ℝ := 0.9 * (θ.S : ℝ)

lemma ws [RegularityAPI] : WValid d.S := d.vocal.sounds.valid

lemma rem_w [StateAPI] [RegularityAPI] (n w) :
    WField.Std d.S d.small d.High (d.pull (d.rems n w)) :=
  (d.sounded n w).remainder.mono_b d.ws (.of_forall (by intro; unfold High; rarith []))

lemma u_w [StateAPI] [RegularityAPI] (w) :
    WField.Std d.S d.big d.High (d.pull (d.u w)) := by
  unfold u
  induction d.N with
  | zero => rw [lift]; exact WField.zero
  | succ n ih =>
    rw [lift_succ]
    have hc : WSmooth.Std d.S.domain (loss d.δ) (fun x => d.coeff n (x 0)) :=
      WSmooth.time (fun x _ => d.coeff_jet n (x 0))
    refine ih.add ?_
    rw [← d.loss_small]
    exact hc.field.smul (d.rem_w n _) d.ws (.of_forall (Nat.cast_nonneg _))

/-- The part of D away from the tips at bounded times. -/
structure Deck (x : Hy (V 4)) : Prop where
  mem : Ev (x ∈ d.D)
  bound : ‖x‖ ≲ 1
  time : x 0 ≲ 1
  away : 1 ≲ ‖x - d.τ.tip.tip (x 0)‖

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Loose (f : V 4 → E) : Prop :=
  ∀ ⦃x : Hy (V 4)⦄, d.Deck x → AllJetAt .base 1 f x

variable {d} {f g : V 4 → E}

lemma Loose.diff (h : ContDiff ℝ ∞ f) : d.Loose f :=
  fun _ hx => limited h hx.bound

lemma Loose.add (h : d.Loose f) (g' : d.Loose g) : d.Loose (f+g) :=
  fun _ hx => (h hx).add (g' hx)
lemma Loose.sub (h : d.Loose f) (g' : d.Loose g) : d.Loose (f-g) :=
  fun _ hx => (h hx).sub (g' hx)

variable (d)

omit [Engine] [Gear.Climate] [Tracks] in
lemma amp_bound {A : ℝ → ℝ} (ha : Steady A) {t : Hy ℝ} (ht : t ≲ 1) :
    A t ≲[Budget.base] 1 :=
  Budget.base.of_bound ((ha.ratio _ 0 (by simpa using ht)).trans (.const _))

lemma loose {A : ℝ → ℝ} (ha : Steady A)
    (h : Away .base d.τ d.M A f) : d.Loose f :=
  fun _ hx => (h.jet_phys hx.mem (Budget.base.of_bound hx.away)).mono (amp_bound ha hx.time)

end

lemma rem_loose [StateAPI] [RegularityAPI] (n w) : d.Loose (d.rems n w).uncurry :=
  (d.loose d.small_breath.toSteady (d.sounded n w).away).sub
    (d.loose d.small_breath.toSteady (d.sounded n w).away_cusp)

lemma u_loose [StateAPI] [RegularityAPI] (w) : d.Loose (d.u w).uncurry := by
  intro x hx
  unfold u
  induction d.N with
  | zero => rw [lift]; exact AllJetAt.zero
  | succ n ih =>
    rw [lift_succ]
    have hc : ContDiff ℝ ∞ (d.coeff n) :=
      contDiff_iff_contDiffAt.mpr fun t =>
        contDiffAt_infty.mpr fun k => ev_const.mp (d.coeff_jet n t k).cd
    have hc' : AllJetAt .base 1 (fun x => d.coeff n (x 0)) x :=
      limited (hc.comp (by fun_prop)) hx.bound
    refine ih.add ?_
    exact (hc'.smul (d.rem_loose n _ hx)).mono (by rw [mul_one])

/-! ## Repair from the lower side -/

abbrev Y := Frame.unchart d.τ.frame

lemma ok (t) : (d.τ.frame t).OK := d.on.reg.ok t trivial
lemma frameCd [RegularityAPI] : ContDiff ℝ ∞ d.τ.frame :=
  d.vocal.sounds.smooth_slots.fst
lemma framePer : Function.Periodic d.τ.frame d.τ.P :=
  fun t => congrArg Slots.frame (d.on.periodic.q t)

lemma YX (x) : d.Y (d.X x) = x := Frame.unchart_chart (d.ok _)
lemma XY (x) : d.X (d.Y x) = x := Frame.chart_unchart (d.ok _)
lemma Xcd [RegularityAPI] : ContDiff ℝ ∞ d.X :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_chart d.frameCd.contDiffAt
lemma Ycd [RegularityAPI] : ContDiff ℝ ∞ d.Y :=
  contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_unchart d.frameCd.contDiffAt (d.ok _)

def T (P : ℝ) : V 4 := tx P 0
section
omit [Engine] [Gear.Climate] [Tracks]

lemma tx_sp_ext {x y : V 4} (h : x 0 = y 0) (g : sp x = sp y) : x = y :=
  (tx_sp x).symm.trans ((congrArg₂ tx h g).trans (tx_sp y))

lemma spT (x : V 4) (P : ℝ) : sp (x + T P) = sp x := add_zero _

lemma unT {E : Type} (f : Ground E) (x : V 4) (P : ℝ) :
    f.uncurry (x + T P) = f (x 0 + P) (sp x) := by
  unfold Ground.uncurry
  rw [spT]
  rfl

end

lemma Xstep (x) : d.X (x + T d.τ.P) = d.X x + T d.τ.P := by
  apply tx_sp_ext
  · rfl
  · rw [spT]
    unfold X Frame.chart
    rw [sp_tx,sp_tx,spT]
    rw [show (x + T d.τ.P) 0 = x 0 + d.τ.P from rfl,d.framePer]

lemma Ystep (x) : d.Y (x + T d.τ.P) = d.Y x + T d.τ.P := by
  rw [← d.YX (d.Y x + T d.τ.P), d.Xstep, d.XY]

def star : F →ₗ[ℝ] F where
  toFun f := Ground.curry (d.S.extend (d.pull f) ∘ d.Y)
  map_add' f g := by
    funext t y
    exact congrFun (d.S.extend_add (d.pull f) (d.pull g)) (d.Y (tx t y))
  map_smul' a f := by
    funext t y
    change d.S.extend (a • d.pull f) (d.Y (tx t y)) = a • d.S.extend (d.pull f) _
    rw [Sector.extend_def, Sector.extend_def]
    unfold LowerOp.act
    exact congrFun ((LowerOp.chosen.spatial d.S.lowerSpace).map_smul a
      (d.pull f ∘ tx (d.Y (tx t y) 0))) _

lemma star_lower [LowerAPI] (f : F) {x} (hx : x ∈ d.S.lower) :
    d.pull (d.star f) x = d.pull f x := by
  change (Ground.curry (d.S.extend (d.pull f) ∘ d.Y)).uncurry (d.X x) = _
  rw [Ground.uncurry_curry, Function.comp_apply, d.YX]
  exact d.S.extend_eqOn _ hx

lemma starCd [LowerAPI] [RegularityAPI] [StateAPI] (w) :
    ContDiff ℝ ∞ (d.star (d.u w)).uncurry := by
  have h := ((d.u_w w).lower d.ws).extend d.ws
    (d.big_breath.cont.mono fun h => h.continuousOn)
  change ContDiff ℝ ∞ (Ground.curry (d.S.extend (d.pull (d.u w)) ∘ d.Y)).uncurry
  rw [Ground.uncurry_curry]
  refine ContDiff.comp ?_ d.Ycd
  exact contDiff_iff_contDiffAt.mpr fun x => contDiffAt_infty.mpr fun k =>
    ev_const.mp (h x (.of_forall trivial) k).cd

lemma interior [SteerAPI] : Interior d.τ :=
  SteerAPI.interior d.on d.off

lemma below [SteerAPI] [RegularityAPI] {f g : F}
    (h : EqOn (d.pull f) (d.pull g) d.S.lower) : Below d.τ f.uncurry g.uncurry := by
  refine d.interior.below_of_lower (ev_const.mp d.ws.valid) rfl (fun _ => ?_)
  exact eventually_mem_nhdsWithin.mono fun _ ⟨_,hx,e⟩ => e ▸ h hx

lemma defect_pull (f : Cx F) (w) (x : V 4) :
    d.pull (defect d.τ.P d.z f w) x =
    d.pull (f w) (x + T d.τ.P) - d.pull (f (w*d.z)) x := by
  unfold pull
  rw [Function.comp_apply, Function.comp_apply,d.Xstep, unT]
  rfl

section

variable [RegularityAPI] [StateAPI]

lemma rem_lower (n w) {x} (hx : x ∈ d.S.lower) :
    d.pull (d.τ.drem (d.x n w)) x = d.pull (d.x n w).u x := by
  have e : d.pull (d.τ.dcusp (d.x n w)) x = 0 :=
    ev_const.mp (d.sounded n w).pure.lower hx
  exact (congrArg (_ - ·) e).trans (sub_zero _)

variable [LowerAPI] [EmitAPI] [SteerAPI]

lemma defect_star (w) :
    Below d.τ (Ground.uncurry (defect d.τ.P d.z (Cx.map d.star d.u) w))
      (d.x 0 w).u.uncurry := by
  refine d.below (fun x hx => ?_)
  have hx' : x + T d.τ.P ∈ d.S.lower := ⟨trivial, by rw [spT]; exact hx.2⟩
  rw [d.defect_pull,Cx.map_apply,Cx.map_apply,d.star_lower _ hx',d.star_lower _ hx,
    ← d.defect_pull,d.defect_u,d.rem_lower _ _ hx]

end

structure Patch where
  h : Cx F
  p : Cx Q
  soft (w) : Soft (h w)
  ht : h.Twist d.τ.P d.z
  smooth (w) : ContDiff ℝ ∞ (p w)
  pt : p.Twist d.τ.P d.z
  fixed (w) :
    let g := d.star (d.u w) + h w
    d.τ.tip.DLaw (inp g (d.q w + p w)) univ ∧
    LowFlat d.τ (op d.τ.tip g.uncurry) ∧ LowFlat d.τ (cons d.τ.tip g.uncurry)

lemma repair [RegularityAPI] [StateAPI] [LowerAPI] [EmitAPI] [SteerAPI] :
    Nonempty d.Patch := by
  obtain ⟨h,p,hs,ht,hp,pt,hf⟩ := SteerAPI.repair d.strong d.heavy
    (h := Cx.map d.star d.u) d.starCd
    (fun w => d.slots_cd (d.qjet w))
    (fun _ => ⟨d.chain.plays _ _,d.chain.drive _ _,d.chain.clear _⟩)
    d.defect_star d.defect_q
  exact ⟨h,p,hs,ht,hp,pt,hf⟩

section
omit [Engine] [Gear.Climate] [Tracks]

lemma T_eq (t) : T t = t • T 1 := by
  funext i
  cases i using Fin.cases <;> simp [T]

lemma center_four (x : Hy (V 4)) (hx : ‖sp x‖ ≲ 1) :
    ‖x - (x 0) • T 1‖ ≲ 1 := by
  simp_rw [← T_eq]
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hx
  filter_upwards with i
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  cases j using Fin.cases with
  | zero => simp [T]
  | succ k =>
    change ‖sp x k - 0‖ ≤ _
    rw [sub_zero]
    exact norm_le_pi_norm ..

end

namespace Patch

variable {d} (r : d.Patch)

def slots : Cx Q := d.q + r.p
def b : Cx F := d.u + r.h
def g (w) := d.star (d.u w) + r.h w

def cusp : Cx F :=
  Cx.map d.playMap (r.b.toLinear.prod r.slots.toLinear)

lemma cusp_eq (w) : r.cusp w = d.play (r.b w) (r.slots w) := d.played ..

/-- Provisional field, after putting the cusp back. -/
def W : Cx F := r.b + r.cusp

lemma ds (w) : defect d.τ.P d.z r.slots w = (d.x 0 w).slots := by
  rw [← d.defect_q]
  funext t
  unfold defect slots
  change d.q w (t+_) + r.p w (t+_) - (d.q (w*_) t + r.p (w*_) t) = _
  rw [r.pt, add_sub_add_right_eq_sub]

lemma db [EmitAPI] (w) :
    defect d.τ.P d.z r.b w = d.τ.drem (d.x 0 w) := by
  rw [← d.defect_u]
  funext t
  unfold defect b
  change d.u w (t+_) + r.h w (t+_) - (d.u (w*_) t + r.h (w*_) t) = _
  rw [r.ht, add_sub_add_right_eq_sub]

end Patch

def pullMap : F →ₗ[ℝ] (V 4 → Ten ℝ) where
  toFun := d.pull
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma buffer_le : buffer θ ≤ d.k := by
  unfold buffer Cusp.N k Turf.xt; upar at d.valid.tower

lemma low_le : d.Low ≤ d.High := by
  unfold Low High Turf.prominence
  push_cast
  upar at d.valid.tower

lemma preview [StationAPI] : Preview.Results d.τ d.M 2 :=
  d.vocal.preview (by norm_num)

variable [RegularityAPI]

lemma validS : d.S.Valid := ev_const.mp d.ws.valid

lemma sp_bound {x : Hy (V 4)} (hx : Ev (x ∈ d.S.domain)) : ‖sp x‖ ≲ 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (hx.mono fun h => (d.validS.norm_lt h.2).le))
    (.const _)

namespace Patch

variable {d} (r : d.Patch)

lemma h_w (w) :
    WSmooth.Std d.S.domain d.big (d.pull (r.h w)) := by
  intro x hx
  refine d.twisted (T 1) (f := Cx.map d.pullMap r.h) ?_ ?_
    (center_four x (d.sp_bound hx)) w
  · exact fun w => (r.soft w).smooth.comp d.Xcd
  · rw [← T_eq]
    intro w y
    change (r.h w).uncurry (d.X (y + _)) = _
    rw [d.Xstep,unT,r.ht]; rfl

variable [StateAPI]

lemma bhigh (w) : WField.Std d.S d.big d.High (d.pull (r.b w)) :=
  (d.u_w w).add (r.h_w w).field

lemma slotjet (w) (t : Hy ℝ) :
    AllJetAt .base (d.big t) (r.slots w) t :=
  (d.qjet w t).add (d.twisted 1 r.smooth (by simpa using r.pt) (center_real t) w)

lemma slotcd (w) : ContDiff ℝ ∞ (r.slots w) :=
  d.slots_cd (r.slotjet w)

lemma gcd [LowerAPI] (w) : ContDiff ℝ ∞ (r.g w).uncurry :=
  (d.starCd w).add (r.soft w).smooth

lemma variation (w) {u : F} (h : d.Canon u) :
    Preview.Variation d.τ d.big (inp u (r.slots w)) :=
  ⟨d.big_breath,rfl,rfl,h.smooth.of_le d.buffer_le,r.slotjet w⟩

variable [EmitAPI] [LawAPI] [Ha.PanelAPI]

lemma b_canon (w) : d.Canon (r.b w) :=
  (d.rest w).1.add (d.canon_soft (r.soft w))

lemma canon (w) : d.Canon (r.W w) := by
  refine (r.b_canon w).add (v := r.cusp w) ?_
  rw [r.cusp_eq]
  exact d.play_canon (r.b_canon w).smooth (r.slotcd w)

lemma dc [SteerAPI] (w) :
    defect d.τ.P d.z r.cusp w = d.τ.dcusp (d.x 0 w) := by
  have step : defect d.τ.P d.z r.cusp w =
      d.play (defect d.τ.P d.z r.b w) (defect d.τ.P d.z r.slots w) := by
    change (fun t => r.cusp w (t + d.τ.P)) - r.cusp (w*d.z) = _
    rw [r.cusp_eq,r.cusp_eq,d.play_step]
    rfl
  rw [step,r.db,r.ds,d.dcusp]
  exact d.interior.dplay (d.rems_canon 0 w).smooth (d.xu_canon 0 w).smooth
    (d.below (fun _ hx => d.rem_lower _ _ hx)) _ _

lemma defectW [SteerAPI] (w) :
    defect d.τ.P d.z r.W w = (d.x 0 w).u := by
  rw [← d.τ.drem_add (d.x 0 w), ← r.db, ← r.dc]
  funext t
  exact add_sub_add_comm (r.b w _) (r.cusp w _) (r.b (w*d.z) _) (r.cusp (w*d.z) _)

variable [StationAPI]

lemma previewed (w) :
    Away .base d.τ d.M d.big (r.cusp w).uncurry ∧
    WPure.Std d.S d.big d.Low (d.pull (r.cusp w)) := by
  rw [r.cusp_eq]
  exact d.preview.dplay (r.variation w (r.b_canon w)) ((r.bhigh w).lower d.ws)

lemma loose (w) : d.Loose (r.W w).uncurry :=
  ((d.u_loose w).add (.diff (r.soft w).smooth)).add
    (d.loose d.big_breath.toSteady (r.previewed w).1)

lemma low (w) : WField.Std d.S d.big d.Low (d.pull (r.W w)) :=
  ((r.bhigh w).mono_b d.ws (.of_forall d.low_le)).add (r.previewed w).2.field

variable [SteerAPI]

lemma below_b (w) : Below d.τ (r.W w).uncurry (r.b w).uncurry := by
  have h := ev_const.mp (r.previewed w).2.lower
  refine d.below (fun x hx => ?_)
  change d.pull (r.b w) x + d.pull (r.cusp w) x = _
  rw [show d.pull (r.cusp w) x = 0 from h hx, add_zero]

lemma play_eq (w) {u : F} (hu : d.Canon u) (e : Below d.τ u.uncurry (r.W w).uncurry) :
    d.play u (r.slots w) = r.cusp w :=
  (d.interior.dplay hu.smooth (r.b_canon w).smooth (e.trans (r.below_b w)) _ _).trans
    (r.cusp_eq w).symm

variable [LowerAPI]

lemma below (w) : Below d.τ (r.W w).uncurry (r.g w).uncurry :=
  (r.below_b w).trans (d.below (fun x hx =>
    congrArg (· + d.pull (r.h w) x) (d.star_lower _ hx).symm))

lemma law (w) {u : F} (hu : d.Canon u) (e : Below d.τ u.uncurry (r.W w).uncurry) :
    d.τ.tip.DLaw (inp u (r.slots w)) univ := by
  intro t ht
  unfold inp
  rw [d.interior.dfield hu.smooth (d.smooth_class (r.gcd w)) (e.trans (r.below w))]
  exact (r.fixed w).1 t ht

lemma op_w (w) : WField.Std d.S d.big (d.High - 3)
    (op d.τ.tip (r.W w).uncurry ∘ d.X) := by
  have hc := r.canon w
  refine (d.preview.wave (r.variation w hc) (r.law w hc (.refl _ _)) (r.low w) ?_).1
  change WField.Std d.S d.big d.High (d.pull (r.W w - d.play (r.W w) (r.slots w)))
  rw [r.play_eq w hc (.refl _ _), show r.W w = r.b w + r.cusp w from rfl,
    add_sub_cancel_right]
  exact r.bhigh w

end Patch
end Chain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
