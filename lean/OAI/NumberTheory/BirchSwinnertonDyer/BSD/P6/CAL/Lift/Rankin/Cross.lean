module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Bright
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Safe
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Parseval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire

/-!
Horizontal and vertical strip calculation.
Triple indexing and Hecke relation to identify product.
Continuation to center.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Horizontal

open Set MeasureTheory

variable {f : ℍ → ℂ} {a : ℕ → ℂ} {t : ℝ} {s : ℂ}

open TwistMoment Function.Periodic in
private lemma wave_sum (hf : QSeries 1 f a) (ha : a 0 = 0) (ht : 0 < t) (x : ℝ) :
    HasSum (fun n : ℕ+ => (a n * Real.exp (-2*π*n*t)) * emono n x) (f (pt x t)) := by
  refine (plus_series hf ha (pt x t)).congr_fun (fun n => ?_)
  rw [mul_assoc, Complex.ofReal_exp, emono, ← Complex.exp_add, qParam, ← Complex.exp_nat_mul,
    coe_pt _ ht]
  congr 2
  push_cast
  linear_combination - 2 * π * n * t * Complex.I_sq

/-- Horizontal diagonal. -/
def bars (f : ℍ → ℂ) (t : ℝ) := band t (fun z => thetaOdd z * conj (f z))

def beat (a : ℕ → ℂ) (n : ℕ+) := strobe n * conj (a n)
def rate (n : ℕ+) := 4 * π * n

lemma bars_sum (hf : QSeries 1 f a) (ha : a 0 = 0) (ht : 0 < t) :
    HasSum (fun n => beat a n * Real.exp (-rate n * t)) (bars f t) := by
  have per : Period 1 (fun z => thetaOdd z * conj (f z)) := by
    intro z
    dsimp only
    rw [hf.period one_ne_zero,odd_period]
  rw [bars, ← interval_band ht per 0, zero_add, intervalIntegral.integral_of_le zero_le_one]
  refine (TwistMoment.cross_parseval (wave_sum odd_series strobe_zero ht)
    (wave_sum hf ha ht)).congr_fun (fun n => ?_)
  rw [beat, rate, show -(4*π*n)*t = -2*π*n*t + -2*π*n*t by ring, Real.exp_add,
    Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

lemma band_chute (ht : 0 < t) (f : ℍ → ℂ) (s : ℂ) :
    band t (chute f s) = (t:ℂ)^2 * (rollX s * ((t:ℂ)^s * bars f t)) := by
  rw [bars]
  unfold band
  simp only [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr (fun x _ => ?_)
  rw [chute,plume,lace,pt_im _ ht]
  ring

lemma zone_mellin (f : ℍ → ℂ) (s : ℂ) :
    zone f s = rollX s * mellin (bars f) (s+1) := by
  rw [zone,mellin,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t (ht : 0 < t)
  dsimp only
  rw [band_chute ht, mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')),
    add_sub_cancel_right, smul_eq_mul]

def gator (z : ℂ) := Complex.Gamma z / (4*(π:ℂ))^z

def piston (a : ℕ → ℂ) (z : ℂ) (n : ℕ+) := beat a n / (n:ℂ)^z

lemma zone_eq (hf : QSeries 1 f a) (ha : a 0 = 0) (hs : s ∈ high)
    {x : ℂ} (hx : HasSum (piston a (s+1)) x) :
    zone f s = gator (s+1) * (rollX s * x) := by
  set z := s+1
  have hz : 0 < z.re := by simp [z]; linarith [hs.1]
  have sm : Summable (fun n => ‖beat a n‖ / rate n ^ z.re) := by
    refine (hx.summable.norm.div_const ((4*π)^z.re)).congr (fun n => ?_)
    rw [piston, norm_div, Complex.norm_natCast_cpow_of_pos n.pos,
      rate, div_div, ← Real.mul_rpow (by positivity) (by positivity), mul_comm _ (4*π)]
  rw [zone_mellin,mul_left_comm (gator z)]
  congr 1
  refine (hasSum_mellin (fun n => Or.inr (show 0 < rate n by unfold rate; positivity)) hz
    (fun _ ht => bars_sum hf ha ht) sm).unique ((hx.mul_left (gator z)).congr_fun (fun n => ?_))
  rw [gator,piston,rate,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast; ring

def gear (a : ℕ → ℂ) (z : ℂ) (v : ℕ+ × ℕ+) :=
  X v.1.val * a (v.1*v.2 : ℕ+) / ((v.1*v.2 : ℕ+):ℂ)^z

lemma gear_sm (ha : LinearSize a) {z : ℂ} (hz : 2 < z.re) : Summable (gear a z) := by
  obtain ⟨A,hA,ha⟩ := ha
  let u (d : ℕ+) := 1 / (d:ℝ)^(z.re-1)
  have hu : Summable u := p_sum (by linarith)
  have hu' : 0 ≤ u := fun _ => one_div_nonneg.mpr (by positivity)
  refine ((hu.mul_of_nonneg hu hu' hu').mul_left A).of_norm_bounded (fun v => ?_)
  rw [gear,norm_div,norm_mul,Complex.norm_natCast_cpow_of_pos (v.1*v.2).pos]
  unfold u
  rw [div_mul_div_comm, one_mul, ← Real.mul_rpow (by positivity) (by positivity),
    ← Nat.cast_mul, ← PNat.mul_coe, Real.rpow_sub_one (by positivity),
    one_div_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (norm_nonneg _) (X_bound _)).trans (ha _)

lemma piston_gear (he : ∀ n, Even n → a n = 0) (hr : ∀ n, conj (a n) = a n)
    {z x : ℂ} (hx : HasSum (gear a z) x) :
    HasSum (piston a z) (2 * x) := by
  refine TwistMoment.collect (hx.mul_left 2) (fun v => v.1*v.2) (fun n => ?_)
  have h : beat a n = 2 * sigma n * a n := by
    rw [beat,hr,strobe,count_pos]
    split
    · rename_i h; rw [he _ h]; simp
    · rfl
  rw [piston,h]
  refine ((((bunch n).mul_left 2).mul_right _).div_const _).congr_fun (fun i => ?_)
  rw [gear,i.property]
  ring

end Horizontal

section Gear

open Common

def ac (E : EC ℚ) (n : ℕ) : ℂ := E.an n

def Twist (E D : EC ℚ) := ∀ n, ac D n = X n * ac E n

lemma ac_size (E : EC ℚ) : LinearSize (ac E) := by
  obtain ⟨C,hC,h⟩ := E.an_bound (show 1/2 < (1:ℝ) by norm_num)
  exact ⟨C,hC.le,fun n => by simpa [ac,Complex.norm_intCast] using h n⟩

def cog (E : EC ℚ) (z : ℂ) (n : ℕ+) := ac E n / (n:ℂ)^z

variable {E D : EC ℚ} {z s : ℂ}

lemma cog_sum (E : EC ℚ) (hz : 3/2 < z.re) : HasSum (cog E z) (E.entireL z) := by
  rw [E.entireL_eq_L hz]
  exact (hasSum_pnat_iff (f := fun n => (E.an n:ℂ) / (n:ℂ)^z)).mpr (by simpa using E.hasSum_an hz)

open TwistMoment in
private lemma hecke (hc : E.conductor = 32) (m n : ℕ+) :
    HasSum (fun i : Fork m n =>
      if Odd i.d.val then (i.d:ℂ) * ac E (i.x*i.y : ℕ+) else 0)
      (ac E m * ac E n) := by
  unfold ac
  rw [← Int.cast_mul, E.an_hecke, hc, Int.cast_sum]
  refine (Fork.hasSum_div m n _).congr_fun ?_
  rintro ⟨j,d,e,rfl,rfl⟩
  have o : j.val.Coprime 32 ↔ Odd j.val :=
    (Nat.coprime_pow_right_iff (show 0 < 5 by decide) _ _).trans Nat.coprime_two_right
  simp [o,Nat.mul_div_cancel_left _ j.pos]

private lemma pprod (d e : ℕ+) (z : ℂ) :
    ((d*e : ℕ+):ℂ)^z = (d:ℂ)^z * (e:ℂ)^z := by
  simpa using Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (d:ℝ) by positivity)
    (show 0 ≤ (e:ℝ) by positivity) z

private lemma splint (j : ℕ+) (s : ℂ) :
    (j:ℂ)^(1+2*s) = ((j:ℂ)^(s+1) * (j:ℂ)^(s+1)) / j := by
  have h : (j:ℂ) ≠ 0 := by exact_mod_cast j.pos.ne'
  rw [eq_div_iff h, ← Complex.cpow_add _ _ h,
    show s+1+(s+1) = (1+2*s)+1 by ring, Complex.cpow_add _ 1 h, Complex.cpow_one]

open TwistMoment in
private lemma keyed (hc : E.conductor = 32) (ht : Twist E D) (m n : ℕ+) (s : ℂ) :
    HasSum (fun i : Fork m n => axle s i.d * gear (ac E) (s+1) (i.x,i.y))
      (cog D (s+1) m * cog E (s+1) n) := by
  rw [cog,cog,div_mul_div_comm,ht,mul_assoc]
  refine (((hecke hc m n).mul_left _).div_const _).congr_fun ?_
  rintro ⟨j,d,e,rfl,rfl⟩
  rw [gear,axle]
  dsimp only
  split
  · rw [pprod,pprod,pprod,splint]
    push_cast
    rw [map_mul]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  · simp

open TwistMoment in
private def spread : ((p : ℕ+ × ℕ+) × Fork p.1 p.2) ≃ ℕ+ × ℕ+ × ℕ+ where
  toFun i := (i.2.d,i.2.x,i.2.y)
  invFun
    | (j,d,e) => ⟨(j*d,j*e), ⟨j,d,e,rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨m,n⟩,j,d,e,h,k⟩
    change j*d = m at h
    change j*e = n at k
    subst m n
    rfl
  right_inv := fun _ => rfl

private lemma cart {A B : Type} {a : A → ℂ} {b : B → ℂ} {x y}
    (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun p : A × B => a p.1 * b p.2) (x*y) :=
  ha.mul hb (.of_norm (ha.summable.norm.mul_norm hb.summable.norm))

def pairL (E D : EC ℚ) (z : ℂ) := E.entireL z * D.entireL z

lemma rolled (hc : E.conductor = 32) (ht : Twist E D) (hs : s ∈ high)
    {x} (hx : HasSum (gear (ac E) (s+1)) x) :
    rollX s * x = pairL E D (s+1) := by
  have h := spread.hasSum_iff.mpr (cart (rollX_sum hs) hx)
  have hz : 3/2 < (s+1).re := by simp; linarith [hs.1]
  rw [pairL,mul_comm _ (D.entireL _)]
  refine HasSum.unique ?_ (cart (cog_sum D hz) (cog_sum E hz))
  exact h.sigma fun p => keyed hc ht p.1 p.2 _

lemma zone_pair (hc : E.conductor = 32) (he : ∀ n, Even n → E.an n = 0)
    (ht : Twist E D) (hs : s ∈ high) :
    zone E.form s = 2 * gator (s+1) * pairL E D (s+1) := by
  have hz : 2 < (s+1).re := by simp; linarith [hs.1]
  have hx := (gear_sm (ac_size E) hz).hasSum
  have hp := piston_gear (fun n h => by simp [ac,he n h]) (fun n => by simp [ac]) hx
  rw [zone_eq E.qSeries_form (ac_size E).zero hs hp,← rolled hc ht hs hx]
  ring

end Gear

section Cross

open Common

def illum (h : ℍ → ℂ) (s : ℂ) := reg (fun z => h z * P s z)

variable {E D : EC ℚ} {c s : ℂ} {h : ℍ → ℂ}

lemma glim (hh : Shadow c E.form h) : AnalyticOnNhd ℂ (illum h) sound :=
  reg_analytic hh sound_open P P_safe P_calm.analytic

lemma glim_lim (hh : Shadow c E.form h) (hs : s ∈ sound) :
    Tendsto (fun T => trunc T (fun z => h z * P s z)) atTop (𝓝 (illum h s)) :=
  reg_tendsto hh (P_safe.comp (fun _ => ⟨_,hs⟩))

lemma cusp (hc : E.conductor = 32) : IsCuspForm grp 2 E.form := by
  simpa [grp,hc] using E.cusp_form

lemma glim_zero (hc : E.conductor = 32) (hh : Shadow c E.form h)
    {G} (hg : Peals G) :
    illum h 0 = 2 * micaScale * (4 * G cm) := by
  refine tendsto_nhds_unique (glim_lim hh sound_zero) ?_
  refine ((lift_diagonal hh (cusp hc) hg).const_mul _).congr (fun T => ?_)
  rw [← trunc_const_mul]
  congr 1
  funext z; rw [P_zero,mul_left_comm]

lemma glim_stokes (hc : E.conductor = 32) (hd : E.form ∣[(2:ℤ)] deck = -E.form)
    (hh : Shadow c E.form h) (hs : s ∈ high) :
    s * illum h s + c * zone E.form s = 0 := by
  have hf := cusp hc
  have hp := hf.controlled.holo.continuous
  have rz := roll_zone hf.invariant hp hd hs (chute_integrable E.qSeries_form (ac_size E) hs)
  have st := shadow_stokes hh hp (G := fun z => s * P s z)
    (F_draws hs) (F_invariant (lower hs)) (F_safe.comp (fun _ => ⟨_,lower hs⟩))
  refine tendsto_nhds_unique ?_ st
  apply Tendsto.add _ (rz.const_mul c)
  refine ((glim_lim hh (lower hs)).const_mul s).congr (fun T => ?_)
  rw [← trunc_const_mul]
  congr 1
  funext z; rw [mul_left_comm]

private lemma base_ne : (4:ℂ)*π ≠ 0 := by simp [Real.pi_ne_zero]

lemma gator_inv (s : ℂ) : AnalyticAt ℂ (fun z => (gator z)⁻¹) s := by
  unfold gator
  simp only [Complex.cpow_def_of_ne_zero base_ne, div_eq_mul_inv,mul_inv_rev,inv_inv]
  exact (analyticAt_const.mul analyticAt_id).cexp.mul
    (Complex.differentiable_one_div_Gamma.analyticAt _)

/-- The quotient by the center variable. -/
def blade (c : ℂ) (h : ℍ → ℂ) (s : ℂ) :=
  illum h s * (gator (s+1))⁻¹ / (-2*c)

lemma blade_analytic (hh : Shadow c E.form h) (hs : s ∈ sound) :
    AnalyticAt ℂ (blade c h) s :=
  ((glim hh s hs).mul ((gator_inv _).comp (analyticAt_id.add analyticAt_const))).div_const

lemma strike (hc : E.conductor = 32) (he : ∀ n, Even n → E.an n = 0)
    (hd : E.form ∣[(2:ℤ)] deck = -E.form)
    (ht : Twist E D) (hh : Shadow c E.form h) (hn : c ≠ 0) (hs : s ∈ sound) :
    pairL E D (s+1) = s * blade c h s := by
  have hp z : AnalyticAt ℂ (pairL E D) z :=
    (E.entireL_differentiable.analyticAt z).mul (D.entireL_differentiable.analyticAt z)
  refine roll (fun s => pairL E D (s+1)) (fun s => s * blade c h s)
    (fun _ _ => (hp _).comp (analyticAt_id.add analyticAt_const))
    (fun _ h => analyticAt_id.mul (blade_analytic hh h)) (fun s hs => ?_) hs
  have k := glim_stokes hc hd hh hs
  rw [zone_pair hc he ht hs] at k
  have hg : gator (s+1) ≠ 0 := by
    apply div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [hs.1]))
    rw [Complex.cpow_def_of_ne_zero base_ne]
    exact Complex.exp_ne_zero _
  rw [blade]
  field_simp
  linear_combination k

lemma center {g v : ℂ → ℂ} (hv : AnalyticAt ℂ v 0)
    (h : ∀ s ∈ sound, g (s+1) = s * v s) :
    HasDerivAt g (v 0) 1 ∧ g 1 = 0 := by
  have h0 : AnalyticAt ℂ v (1-1) := by simpa
  have ht := (hasDerivAt_id' (1:ℂ)).sub_const 1
  have h' := ht.mul (h0.differentiableAt.hasDerivAt.comp (h := fun z => z-1) 1 ht)
  refine ⟨?_, by simpa using h 0 sound_zero⟩
  have u : HasDerivAt (fun z => (z-1) * v (z-1)) (v 0) 1 := by simpa using! h'
  apply u.congr_of_eventuallyEq
  filter_upwards [ht.continuousAt (sound_open.mem_nhds (by simpa using sound_zero))] with z hz
  simpa using h (z-1) hz

theorem crossing (E D : EC ℚ) (hc : E.conductor = 32)
    (he : ∀ n, Even n → E.an n = 0) (hd : E.form ∣[(2:ℤ)] deck = -E.form)
    (ht : ∀ n, D.an n = quadraticChar (ZMod 7) n * E.an n)
    (A H : ℝ) (ha : 0 < A)
    {h G} (hh : Shadow (4 * (π:ℂ)^2 * (-32) / A) E.form h)
    (hg : Peals G) (hval : G cm = 4 * H) :
    HasDerivAt (fun z => E.entireL z * D.entireL z)
      ((A:ℂ) / (2 * (Real.sqrt 7 : ℝ)) * H) 1 ∧
      E.entireL 1 * D.entireL 1 = 0 := by
  have hT : Twist E D := by
    intro n
    rw [ac,ht,Int.cast_mul,X_apply,ac]
  set c := 4 * (π:ℂ)^2 * (-32) / A
  have hp : (π:ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hA : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hn : c ≠ 0 := by simp [c,hp,hA]
  have e : blade c h 0 = (A:ℂ) / (2 * Real.sqrt 7) * H := by
    rw [blade,glim_zero hc hh hg,hval,micaScale,zero_add,gator,Complex.Gamma_one,
      Complex.cpow_one]
    unfold c
    push_cast
    field_simp
    ring
  rw [← e]
  exact center (g := pairL E D) (blade_analytic hh sound_zero)
    (fun _ hs => strike hc he hd hT hh hn hs)

end Cross

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
