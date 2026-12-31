module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Basic
public import OAI.Analysis.AsymptoticField.ElemReg
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.NI
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Scales and crossings

Parameters from `Basic`. Order and norm bills for the resonance width
Δ, jump heights, carriers, and gain clock. The numerical lower bound on
the grazing-density integral controls our price of the higher-harmonic
crossings; see `area_lower`.

Convenience: `open scoped ShearAmplifier.Estimates` for valuation bounds with `trop`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier

open Analysis.AsymptoticField Set
open Real (exp)

variable [Scale] [p : Params]
open scoped FastCol

lemma sp_pos (a) : 0 < sp a := cpowN_pos _
lemma S_pos : 0 < S := cpowN_pos _
lemma norm_S : ‖S‖ = cap 700 := norm_cpowN _
lemma B_pos : 0 < B := cpowN_pos _
lemma norm_B : ‖B‖ = exp (Expo.κ * 0.82) := norm_cpowN _
lemma α_pos : 0 < α := cpowN_pos _
lemma norm_α : ‖α‖ = exp (Expo.κ * (-1.23)) := norm_cpowN _
lemma P₀_pos : 0 < P₀ := cpowN_pos _
lemma norm_P₀ : ‖P₀‖ = cap 730 := norm_cpowN _
lemma probe_pos : 0 < probe := div_pos P₀_pos (pow_pos B_pos _)
lemma norm_probe : ‖probe‖ = cap 730 / ‖B‖ ^ 2 := by simp [probe, norm_P₀]

lemma mu_pos : 0 < mu := mul_pos (mul_pos zero_lt_two cpi_pos) probe_pos
lemma norm_mu : ‖mu‖ = ‖probe‖ := by unfold mu; trop [norm_cpi]

lemma theta_pos : 0 < theta := by
  have h : 1 < cpowN (p.B 797) := col_lt (cpowN_pos _).le (by trop [lin% p.B_pos 797])
  unfold theta
  tiny_linarith [lt_cfloor_add_one (cpowN (p.B 797)), sp_pos (-5)]

lemma norm_theta : ‖theta‖ = cap 797 := by
  set x := cpowN (p.B 797)
  have h := norm_mono (sub_nonneg.mpr (cfloor_le x)) (show x - cfloor x ≤ 1 by
    tiny_linarith [lt_cfloor_add_one x])
  unfold theta
  trop [h, lin% p.B_pos 797, lin% p.B_pos 700]

lemma α₂_pos : 0 < α₂ := div_pos probe_pos theta_pos
lemma norm_α₂ : ‖α₂‖ = ‖probe‖ / cap 797 := by simp [α₂, norm_theta]

/-! ### Jump parameters -/

open Grazing

lemma Δ_pos : 0 < Δ := cpowN_pos _

lemma norm_Δ : ‖Δ‖ = Real.exp (-(Expo.shear / 100)) := norm_cpowN _

lemma norm_Δ_lt_one : ‖Δ‖ < 1 := by trop [norm_Δ, lin% p.B_pos 700]

lemma gain_pos : 0 < gain := cpowN_pos _

lemma norm_gain : ‖gain‖ = cap 900 := norm_cpowN _

lemma fixed_lt_Λ (r : ℝ) : fixed r < Λ := fixed_lt_clog_cpowN r (p.B_pos _)

lemma Λ_pos : 0 < Λ := by simpa using fixed_lt_Λ 0

lemma Λ_expOK : ExpOK Λ := expOK_clog gain

lemma cexp_Λ : cexp Λ = gain := cexp_clog gain_pos

lemma norm_Λ : ‖Λ‖ = 1 := by
  unfold Λ gain
  rw [clog_cpowN, norm_mul, norm_clog_cpowN_one, norm_fixed (p.B_pos _).ne', mul_one]

omit p in
private lemma E_one_pos : 0 < cexp 1 := cexp_pos ExpOK.one (ExpOK.of_nonpos (by norm_num))

omit p in
private lemma norm_E_one : ‖cexp 1‖ = 1 := by
  rw [← fixed_one, cexp_fixed, norm_fixed (Real.exp_pos _).ne']

lemma a₁_add_a₂ : a₁ + a₂ = 2 := add_sub_cancel ..

lemma a₁_one_le : 1 ≤ a₁ := le_add_of_nonneg_right (csqrt_nonneg _)

lemma a₁_pos : 0 < a₁ := one_pos.trans_le a₁_one_le

lemma a₁_mul_a₂ : a₁ * a₂ = (Δ * cexp 1) ^ 2 := by
  have h := sq_csqrt (sub_nonneg.mpr
    (col_lt (a := (Δ * cexp 1) ^ 2) zero_le_one (by trop [norm_Δ_lt_one, norm_E_one])).le)
  unfold a₂ a₁
  linear_combination -h

lemma a₂_pos : 0 < a₂ :=
  pos_of_mul_pos_right (a₁_mul_a₂.symm ▸ sq_pos_of_pos (mul_pos Δ_pos E_one_pos)) a₁_pos.le

lemma jumps : csqrt a₁ * csqrt a₂ = Δ * cexp 1 := by
  apply (sq_eq_sq₀ (mul_nonneg (csqrt_nonneg _) (csqrt_nonneg _))
    (mul_pos Δ_pos E_one_pos).le).mp
  rw [mul_pow, sq_csqrt a₁_pos.le, sq_csqrt a₂_pos.le, a₁_mul_a₂]

lemma norm_a₁ : ‖a₁‖ = 1 := by
  have h : a₁ ≤ 2 := by
    rw [← a₁_add_a₂]
    exact le_add_of_nonneg_right a₂_pos.le
  trop [norm_mono a₁_pos.le h, norm_mono zero_le_one a₁_one_le]

lemma norm_a₂ : ‖a₂‖ = ‖Δ‖ ^ 2 := by
  rw [← one_mul ‖a₂‖, ← norm_a₁, ← norm_mul, a₁_mul_a₂, norm_pow, norm_mul, norm_E_one, mul_one]

lemma sqrtΔ_pos : 0 < csqrt Δ := csqrt_pos.mpr Δ_pos
lemma sqrtΔ_norm : ‖csqrt Δ‖ = √‖Δ‖ := norm_csqrt Δ_pos.le

lemma speed_pos : 0 < speed := div_pos S_pos sqrtΔ_pos
lemma norm_speed : ‖speed‖ = ‖S‖ / √‖Δ‖ := by rw [speed, norm_div, sqrtΔ_norm]

lemma lip_pos : 0 < lip := inv_pos.mpr (csqrt_pos.mpr Λ_pos)

lemma norm_lip : ‖lip‖ = 1 := by unfold lip; rw [norm_inv, norm_csqrt Λ_pos.le, norm_Λ]; simp

lemma lip_lt_fixed {r : ℝ} (hr : 0 < r) : lip < fixed r := by
  have hp : 0 < fixed r := by simpa using fixed_lt.mpr hr
  rw [lip, inv_lt_comm₀ (csqrt_pos.mpr Λ_pos) hp, ← not_le, csqrt_le_left (inv_pos.mpr hp).le,
    ← fixed_inv, pow_two, ← fixed_mul]
  exact (fixed_lt_Λ _).not_ge

lemma lip_small : lip < 1 / 1000000 := by
  have e := lip_lt_fixed (by norm_num : (0 : ℝ) < 1 / 1000000)
  rwa [fixed_div, fixed_one,
    show fixed (1000000 : ℝ) = 1000000 from map_ofNat fixedHom 1000000] at e

lemma half_lt_cut : 1 / 2 < cut := by
  unfold cut
  tiny_linarith [lip_small]

lemma cut_pos : 0 < cut := lt_trans (by norm_num) half_lt_cut

lemma cut_lt_one : cut < 1 := sub_lt_self _ lip_pos

lemma norm_cut : ‖cut‖ = 1 := by
  trop [norm_mono cut_pos.le cut_lt_one.le, norm_mono (by positivity) half_lt_cut.le]

omit p in
lemma ni_density {S : Set 𝓡} : NearlyInternalOn density S :=
  ((NearlyInternalOn.const 1).sub (NearlyInternalOn.id.pow 4)).csqrt

lemma sq_density {x : 𝓡} (hx : |x| ≤ cut) : density x ^ 2 = 1 - x ^ 4 := by
  apply sq_csqrt
  rw [sub_nonneg, ← (by decide : Even 4).pow_abs]
  exact pow_le_one₀ (abs_nonneg x) (hx.trans cut_lt_one.le)

omit p in
lemma density_le (x : 𝓡) : density x ≤ 1 := by
  rw [density, csqrt_le_left zero_le_one, one_pow]
  exact sub_le_self _ (by positivity)

private lemma density_lower {x : 𝓡} (hx : x ∈ Icc (-cut) cut) :
    1 - x ^ 4 / 2 - x ^ 8 / 2 ≤ density x := by
  have sq := sq_density (abs_le.mpr hx)
  have h : 0 ≤ 1 - x ^ 4 := sq ▸ sq_nonneg _
  have h4 : 0 ≤ x ^ 4 := by positivity
  rw [show 1 - x ^ 4 / 2 - x ^ 8 / 2 = (1 - x ^ 4) * (1 + x ^ 4 / 2) by ring,
    ← sq_le_sq₀ (mul_nonneg h (by positivity)) (show 0 ≤ density x from csqrt_nonneg _), sq]
  rw [← sub_nonneg, show 1 - x ^ 4 - ((1 - x ^ 4) * (1 + x ^ 4 / 2)) ^ 2 =
    (1 - x ^ 4) * x ^ 8 * (3 + x ^ 4) / 4 by ring]
  positivity

/-- Polynomial minorant, to calibrate the transverse crossing cost. -/
lemma area_lower : 168 / 100 ≤ area := by
  have L : intervalIntegral (-cut) cut (fun x => 1 - x ^ 4 / 2 - x ^ 8 / 2) ≤ area :=
    intervalIntegral_mono (by tiny_linarith [cut_pos])
      (NearlyInternalOn.sub (.sub (.const _) (.div (.pow .id _) (.const _) (fun _ _ => by norm_num)))
        (.div (.pow .id _) (.const _) (fun _ _ => by norm_num)))
      ni_density (fun _ => density_lower)
  refine le_trans ?_ L
  rw [intervalIntegral_eq_sub (F := fun x => x - x ^ 5 / 10 - x ^ 9 / 18)]
  · rw [show -(cut) = (-1) * cut by simp, mul_pow, mul_pow]
    have C := cut_lt_one.le
    have h : 1 - cut < 1 / 1000000 := by simpa [cut] using lip_small
    norm_num
    tiny_linarith [pow_le_one₀ cut_pos.le C (n := 5), pow_le_one₀ cut_pos.le C (n := 9)]
  · fun_prop (disch := (intros; norm_num))
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    have h := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 5 x).div_const 10)).sub
      ((hasDerivAt_pow 9 x).div_const 18)
    convert h using 1
    norm_num; ring

lemma area_pos : 0 < area := lt_of_lt_of_le (by norm_num) area_lower

lemma area_upper : area ≤ 2 := by
  have ht := intervalIntegral_mono (neg_le_self cut_pos.le) ni_density
    (.const 1) (fun x _ => density_le x)
  rw [intervalIntegral_const, smul_eq_mul, mul_one] at ht
  exact ht.trans (by tiny_linarith [cut_lt_one])

lemma norm_area : ‖area‖ = 1 := by
  trop [norm_mono area_pos.le area_upper, norm_mono (by positivity) area_lower]

lemma power_pos : 0 < power :=
  mul_pos (div_pos (mul_pos zero_lt_two Λ_pos) area_pos) speed_pos

lemma norm_power : ‖power‖ = ‖speed‖ := by unfold power; trop [norm_Λ, norm_area]

lemma burst_pos : 0 < burst := div_pos power_pos Δ_pos

lemma norm_burst : ‖burst‖ = ‖S‖ / √‖Δ‖ / ‖Δ‖ := by
  rw [burst, norm_div, norm_power, norm_speed]

namespace Estimates
attribute [scoped trop_rule] norm_abs_eq_norm norm_S norm_B norm_α norm_P₀ norm_probe
  norm_mu norm_theta norm_α₂ norm_gain norm_Λ norm_cut norm_area norm_Δ norm_a₁
  norm_a₂ norm_lip norm_speed sqrtΔ_norm norm_power norm_burst norm_cpi
end Estimates

lemma strictMono_u (f) : StrictMono (u f) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) S_pos

/-! ### Resonance clock -/

variable {f t : 𝓡}

lemma cutL_lt (f : 𝓡) : cutL f < f := sub_lt_self _ (div_pos cut_pos speed_pos)

lemma lt_cutR (f : 𝓡) : f < cutR f := lt_add_of_pos_right _ (div_pos cut_pos speed_pos)

lemma strictMono_v (f) : StrictMono (v f) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) speed_pos

lemma v_eq (f t) : v f t = u f t / csqrt Δ := by unfold v u speed; ring

lemma v_cutL (f) : v f (cutL f) = -cut := by
  rw [cutL, v, add_sub_cancel_left, mul_neg, mul_div_cancel₀ _ speed_pos.ne']

lemma v_cutR (f) : v f (cutR f) = cut := by
  rw [cutR, v, add_sub_cancel_left, mul_div_cancel₀ _ speed_pos.ne']

lemma cutL_u (f) : u f (cutL f) = -cut * csqrt Δ := by
  rw [← div_eq_iff sqrtΔ_pos.ne', ← v_eq, v_cutL]

lemma cutR_u (f) : u f (cutR f) = cut * csqrt Δ := by
  rw [← div_eq_iff sqrtΔ_pos.ne', ← v_eq, v_cutR]

lemma monotone_progress (f : 𝓡) : Monotone (progress f) := by
  intro s t hst
  have hv := (strictMono_v f).monotone hst
  unfold progress
  apply div_le_div_of_nonneg_right _ area_pos.le
  rw [← intervalIntegral_add_adjacent (c := min cut (max (-cut) (v f t)))
    (b := min cut (max (-cut) (v f s))) ni_density ni_density]
  exact le_add_of_nonneg_right
    (intervalIntegral_nonneg (by gcongr) ni_density (fun _ _ => csqrt_nonneg _))

lemma progress_pre (h : t ≤ cutL f) : progress f t = 0 := by
  have h' := (strictMono_v f).monotone h
  rw [v_cutL] at h'
  rw [progress, max_eq_left h', min_eq_right
    (neg_le_self cut_pos.le), intervalIntegral_same, zero_div]

lemma progress_post (h : cutR f ≤ t) : progress f t = 1 := by
  have h' := (strictMono_v f).monotone h
  rw [v_cutR] at h'
  rw [progress, min_eq_left (h'.trans (le_max_right ..))]
  exact div_self area_pos.ne'

lemma progress_nonneg (f t : 𝓡) : 0 ≤ progress f t :=
  (progress_pre (min_le_left (cutL f) t)).symm.trans_le
    (monotone_progress f (min_le_right ..))

lemma progress_le_one (f t : 𝓡) : progress f t ≤ 1 :=
  (monotone_progress f (le_max_right (cutR f) t)).trans_eq
    (progress_post (le_max_left ..))

lemma logRise_expOK (f t : 𝓡) : ExpOK (Λ * progress f t) :=
  Λ_expOK.mono (mul_le_of_le_one_right Λ_pos.le (progress_le_one ..))

lemma monotone_rise (f : 𝓡) : Monotone (rise f) := fun _ _ h =>
  cexp_le_cexp (logRise_expOK ..)
    (mul_le_mul_of_nonneg_left (monotone_progress _ h) Λ_pos.le)

lemma rise_pre (h : t ≤ cutL f) : rise f t = 1 := by simp [rise, progress_pre h]

lemma rise_post (h : cutR f ≤ t) : rise f t = gain := by simp [rise, progress_post h, cexp_Λ]

lemma one_le_rise (f t : 𝓡) : 1 ≤ rise f t :=
  (rise_pre (min_le_left (cutL f) t)).symm.trans_le (monotone_rise f (min_le_right ..))

lemma rise_le_gain (f t : 𝓡) : rise f t ≤ gain :=
  (monotone_rise f (le_max_right (cutR f) t)).trans_eq (rise_post (le_max_left ..))

lemma rise_pos (f t : 𝓡) : 0 < rise f t := one_pos.trans_le (one_le_rise ..)

lemma monotone_norm_rise (f : 𝓡) : Monotone (fun t => ‖rise f t‖) :=
  fun _ _ h => norm_mono (rise_pos ..).le (monotone_rise _ h)

lemma one_le_norm_rise (f t : 𝓡) : 1 ≤ ‖rise f t‖ := by
  simpa using norm_mono zero_le_one (one_le_rise f t)

lemma norm_rise_le (f t : 𝓡) : ‖rise f t‖ ≤ cap 900 := by
  rw [← norm_gain]
  exact norm_mono (rise_pos ..).le (rise_le_gain ..)

lemma progress_mid (f : 𝓡) : progress f f = 1 / 2 := by
  have e := intervalIntegral_affine (a := -cut) (b := 0) (c := 0) (d := -1) ni_density
  have de (x : 𝓡) : density (-x) = density x := by
    simp [density, (by decide : Even 4).neg_pow]
  simp only [mul_neg_one, zero_add, de, neg_neg, neg_zero, neg_smul, one_smul] at e
  rw [intervalIntegral_symm ni_density (a := (0 : 𝓡)) (b := cut), neg_inj] at e
  rw [progress, v, sub_self, mul_zero, max_eq_right (neg_nonpos.mpr cut_pos.le),
    min_eq_right cut_pos.le, div_eq_iff area_pos.ne', area,
    ← intervalIntegral_add_adjacent (b := 0) (c := cut) ni_density ni_density, e]
  ring

lemma norm_rise_mid (f : 𝓡) : ‖rise f f‖ = Real.exp (Expo.gain / 2) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le, ← norm_pow, pow_two, rise,
    ← cexp_add (logRise_expOK ..) (logRise_expOK ..), progress_mid,
    show Λ * (1 / 2) + Λ * (1 / 2) = Λ by ring, cexp_Λ, norm_gain, pow_two,
    ← Real.exp_add, add_halves]

lemma norm_progress_sub (f g t s : 𝓡) :
    ‖progress f t - progress g s‖ ≤ ‖speed‖ * ‖(t - f) - (s - g)‖ := by
  let clip (x : 𝓡) := min cut (max (-cut) x)
  have hc (x y : 𝓡) : ‖clip x - clip y‖ ≤ ‖x - y‖ := by
    apply norm_le_norm_of_abs_le_abs
    apply (abs_min_sub_min_le_max ..).trans
    exact max_le (by simp) ((abs_max_sub_max_le_max ..).trans (max_le (by simp) le_rfl))
  have hd (x : 𝓡) : ‖density x‖ ≤ 1 := by
    rw [← norm_one (α := 𝓡)]
    exact norm_mono (csqrt_nonneg _) (density_le x)
  rw [progress, progress, ← sub_div, norm_div, norm_area, div_one,
    ← intervalIntegral_add_adjacent (b := clip (v g s)) ni_density ni_density, add_sub_cancel_left]
  apply (norm_intervalIntegral_le ni_density (fun x _ => hd x)).trans
  rw [mul_one]
  apply (hc _ _).trans
  rw [v, v, ← mul_sub, norm_mul]

/-- The rise in valuation is unaffected by slips below the resonance time scale. -/
lemma norm_rise_congr {f g t s : 𝓡}
    (h : ‖(t - f) - (s - g)‖ * ‖speed‖ < 1) :
    ‖rise f t‖ = ‖rise g s‖ := by
  have e : ‖Λ * progress f t - Λ * progress g s‖ < 1 := by
    rw [← mul_sub, norm_mul, norm_Λ, one_mul]
    apply lt_of_le_of_lt (norm_progress_sub ..)
    rwa [mul_comm]
  have step (a b : 𝓡) (hb : ExpOK b) (hd : ‖a - b‖ < 1) :
      ‖cexp a‖ ≤ ‖cexp b‖ := by
    have hle : a ≤ b + 1 := by
      rw [add_comm, ← sub_le_iff_le_add]
      exact (col_lt zero_le_one (by trop [hd])).le
    apply (norm_cexp_mono (hb.add ExpOK.one) hle).trans
    rw [cexp_add hb ExpOK.one, norm_mul, norm_E_one, mul_one]
  exact (step _ _ (logRise_expOK ..) e).antisymm
    (step _ _ (logRise_expOK ..) (by rwa [norm_sub_rev]))

namespace Estimates
lemma rise_range (f t) : Trop.Trigger ‖rise f t‖ (1 ≤ ‖rise f t‖ ∧ ‖rise f t‖ ≤ cap 900) :=
  ⟨one_le_norm_rise f t, norm_rise_le f t⟩
attribute [scoped trop_rule] rise_range
end Estimates

/-! Compensating high harmonics. Continuous inner damping dominated in integral
by the sharp clips of the log weight. Cf. time windows in Paper III §RH. -/
open scoped Estimates

/-- Approximate slope length (in u). -/
def span (m : 𝓡) := Δ * m / loc m

/-- Half-length of the guaranteed damping window (in u). -/
def rim (m : 𝓡) := 5005 / 10000 * span m

def rate := 6 / 10 * (Λ * S / csqrt Δ)

/-- A tent with plateau, supported in the slope. -/
def damper (m x : 𝓡) :=
  min 1 (max 0 ((rampWidth m / 2 - |x|) / (rampWidth m / 2 - rim m)))

/-- Damping rate used in the amplifier to neutralize transverse crossings. -/
def damp (m f t : 𝓡) :=
  rate * (damper m (u f t - loc m) + damper m (u f t - -loc m))

lemma rate_pos : 0 < rate :=
  mul_pos (by norm_num) (div_pos (mul_pos Λ_pos S_pos) sqrtΔ_pos)

variable {m : 𝓡}

omit [Params] in
lemma loc_pos (hm : 2 ≤ m) : 0 < loc m := csqrt_pos.mpr (by tiny_linarith)
lemma span_pos (hm : 2 ≤ m) : 0 < span m :=
  div_pos (mul_pos Δ_pos (by tiny_linarith)) (loc_pos hm)
lemma width_eq (m : 𝓡) : rampWidth m = 1002 / 1000 * span m := by
  unfold rampWidth span; ring
lemma margin (hm : 2 ≤ m) : rim m < rampWidth m / 2 := by
  rw [width_eq, rim]
  tiny_linarith [span_pos hm]

lemma damper_nonneg (m x : 𝓡) : 0 ≤ damper m x :=
  le_min zero_le_one (le_max_left ..)
lemma damper_le (m x : 𝓡) : damper m x ≤ 1 := min_le_left ..
lemma damper_out (hm : 2 ≤ m) {x} (h : rampWidth m / 2 ≤ |x|) : damper m x = 0 := by
  unfold damper
  rw [max_eq_left, min_eq_right zero_le_one]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (margin hm).le)
lemma damper_in (hm : 2 ≤ m) {x} (h : |x| ≤ rim m) : damper m x = 1 :=
  min_eq_left ((show _ ≤ _ / _ from
    (one_le_div (sub_pos.mpr (margin hm))).mpr (sub_le_sub_left h _)).trans (le_max_right ..))

lemma ni_damper (hm : 2 ≤ m) (f a : 𝓡) {s} :
    NearlyInternalOn (fun t => damper m (u f t - a)) s := by
  have h := (sub_pos.mpr (margin hm)).ne'
  unfold damper u
  exact NearlyInternalOn.min (.const _) (.max (.const _) (.div (.sub (.const _)
    (.abs (.sub (.mul (.const _) (.sub .id (.const _))) (.const _))))
    (.const _) (fun _ _ => h)))

lemma surj_u (f) : Function.Surjective (u f) := by
  intro x
  refine ⟨x / S + f, ?_⟩
  rw [u, add_sub_cancel_right, mul_div_cancel₀ _ S_pos.ne']

/-- Split any subinterval at a threshold in the focus coordinate. -/
lemma splitAt (f x : 𝓡) (P : 𝓡 → 𝓡 → Prop)
    (cat : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    {a b} (h : a ≤ b)
    (left : ∀ i j, i ≤ j → Icc i j ⊆ Icc a b → (∀ t ∈ Icc i j, u f t ≤ x) → P i j)
    (right : ∀ i j, i ≤ j → Icc i j ⊆ Icc a b → (∀ t ∈ Icc i j, x ≤ u f t) → P i j) :
    P a b := by
  obtain ⟨s, rfl⟩ := surj_u f x
  have mono := (strictMono_u f).monotone
  rcases le_total b s with l | l
  · exact left _ _ h Subset.rfl fun _ ht => mono (ht.2.trans l)
  rcases le_total s a with r | r
  · exact right _ _ h Subset.rfl fun _ ht => mono (r.trans ht.1)
  exact cat _ _ _ r l
    (left _ _ r (Icc_subset_Icc le_rfl l) fun _ ht => mono ht.2)
    (right _ _ l (Icc_subset_Icc r le_rfl) fun _ ht => mono ht.1)

lemma antitone_ramp (m a) : Antitone (ramp m a) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_left h _))

private lemma intervalIntegral_damper (hm : 2 ≤ m) (f a) {s t} (hst : s ≤ t) :
    S * intervalIntegral s t (fun τ => damper m (u f τ - a)) ≤
      ramp m a (u f s) - ramp m a (u f t) := by
  let P := fun s t => S * intervalIntegral s t (fun τ => damper m (u f τ - a)) ≤
    ramp m a (u f s) - ramp m a (u f t)
  have cat : ∀ i j k, i ≤ j → j ≤ k → P i j → P j k → P i k := by
    intro i j k _ _ a b
    dsimp only [P]
    rw [← intervalIntegral_add_adjacent (b := j) (ni_damper hm ..) (ni_damper hm ..), mul_add]
    exact (add_le_add a b).trans_eq (sub_add_sub_cancel ..)
  have out {i j} (h : i ≤ j) (hle : ∀ τ ∈ Icc i j, rampWidth m / 2 ≤ |u f τ - a|) :
      P i j := by
    dsimp only [P]
    rw [intervalIntegral_eq_zero_of_uIcc, mul_zero]
    · exact sub_nonneg.mpr (antitone_ramp m a ((strictMono_u f).monotone h))
    rw [uIcc_of_le h]
    exact fun τ ht => damper_out hm (hle τ ht)
  refine splitAt f (a - rampWidth m / 2) P cat hst (fun i j h _ left =>
    out h (fun τ ht => le_trans (by tiny_linarith [left τ ht]) (neg_le_abs _))) ?_

  intro i j h _ lo
  refine splitAt f (a + rampWidth m / 2) P cat h ?_ (fun i j h _ right =>
    out h (fun τ ht => le_trans (by tiny_linarith [right τ ht]) (le_abs_self _)))
  intro i j h sub hi
  have r τ (ht : τ ∈ Icc i j) :
      ramp m a (u f τ) = a + rampWidth m / 2 - u f τ := by
    rw [ramp, max_eq_right (sub_nonneg.mpr (hi τ ht)), min_eq_right]
    tiny_linarith [lo τ (sub ht)]
  unfold P
  rw [r _ ⟨le_rfl, h⟩, r _ ⟨h, le_rfl⟩]
  have l := intervalIntegral_mono h (ni_damper hm f a) (.const 1) (fun τ _ => damper_le ..)
  refine (mul_le_mul_of_nonneg_left l S_pos.le).trans_eq ?_
  rw [intervalIntegral_const, smul_eq_mul]
  unfold u
  ring

lemma damp_nonneg (m f t) : 0 ≤ damp m f t :=
  mul_nonneg rate_pos.le (add_nonneg (damper_nonneg ..) (damper_nonneg ..))

lemma ni_damp (hm : 2 ≤ m) (f) {s} : NearlyInternalOn (damp m f) s :=
  NearlyInternalOn.mul (.const _) ((ni_damper hm ..).add (ni_damper hm ..))

/-- The integrated damping fits under the growth schedule on every subinterval. -/
lemma intervalIntegral_damp (hm : 2 ≤ m) (f) {s t} (hst : s ≤ t) :
    intervalIntegral s t (damp m f) ≤ Λ * (bump m f s - bump m f t) := by
  have n := (@ni_damper _ _ m hm f (loc m) (uIcc s t))
  have n' := (@ni_damper _ _ m hm f (-loc m) (uIcc s t))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (add_le_add (intervalIntegral_damper hm f (loc m) hst)
      (intervalIntegral_damper hm f (-loc m) hst))
    (mul_nonneg Λ_pos.le (div_nonneg (by norm_num : (0 : 𝓡) ≤ 6 / 10) sqrtΔ_pos.le))).trans_eq ?_)
  · refine le_of_eq ((intervalIntegral_smul (n.add n') rate).trans ?_)
    rw [intervalIntegral_add n n', smul_eq_mul, ← mul_add, ← mul_assoc]
    congr 1
    unfold rate
    ring
  unfold bump
  ring

lemma damp_hit (hm : 2 ≤ m) {f t} (h : |(|u f t|) - loc m| ≤ rim m) : rate ≤ damp m f t := by
  unfold damp
  refine le_mul_of_one_le_right rate_pos.le ?_
  by_cases hu : 0 ≤ u f t
  · rw [abs_of_nonneg hu] at h
    rw [damper_in hm h]
    exact le_add_of_nonneg_right (damper_nonneg ..)
  · rw [abs_of_neg (not_le.mp hu)] at h
    have hi : |u f t - -loc m| ≤ rim m := by
      simpa [add_comm] using (abs_neg (-u f t - loc m)).trans_le h
    rw [damper_in hm hi]
    exact le_add_of_nonneg_left (damper_nonneg ..)

omit [Params] in
lemma sq_loc (hm : 2 ≤ m) : (loc m) ^ 2 = m - 1 := sq_csqrt (by tiny_linarith)

omit [Params] in
lemma norm_loc (hm : 2 ≤ m) : ‖loc m‖ ^ 2 = ‖m‖ ∧ 1 ≤ ‖m‖ := by
  have hm' : 1 ≤ m - 1 := by tiny_linarith
  rw [← norm_pow, sq_loc hm]
  constructor
  · have h := norm_mono zero_le_one hm'
    have k := norm_mono (zero_le_one.trans hm') (sub_le_self m zero_le_one)
    trop [h, k]
  · trop [norm_mono zero_le_one (show 1 ≤ m by tiny_linarith)]

lemma norm_rim (hm : 2 ≤ m) : ‖rim m‖ = ‖Δ‖ * ‖loc m‖ := by
  unfold rim span
  trop [norm_loc hm]

omit [Params] in
lemma base_norm (x : 𝓡) : ‖1 + x ^ 2‖ = max 1 (‖x‖ ^ 2) := by
  trop [norm_add_of_nonneg zero_le_one (sq_nonneg x)]

/-- Transverse crossing hypothesis: near-model dimensionless wavenumber `k`. -/
def Grazes (m x k : 𝓡) := ‖(1 + x ^ 2) * k - m‖ < ‖Δ‖ * ‖m‖

namespace Grazes

variable [Separated p] {x k : 𝓡} (g : Grazes m x k)
include g

omit [Params] [Separated p] g in
private lemma quad (hm : 2 ≤ m) (x k : 𝓡) :
    ‖(|x| - loc m) * (|x| + loc m)‖ =
      ‖(1 + x ^ 2) * (1 - k) + ((1 + x ^ 2) * k - m)‖ := by
  apply congrArg norm
  rw [mul_comm, ← sq_sub_sq, sq_loc hm, sq_abs]
  ring

/-- At a crossing (within `rim m`), k≈1 significantly better than O(1). -/
lemma hit (hm : 2 ≤ m) (hr : |(|x|) - loc m| ≤ rim m) :
    ‖1 - k‖ ≤ ‖Δ‖ := by
  unfold Grazes at g
  trop [quad hm x k, g, norm_loc hm, norm_rim hm, norm_le_of_abs_le hr, base_norm x]

/-- Outside the rim, detuning `|1-k|` beats the coupling scale Δ. -/
lemma out (hm : 2 ≤ m) (hr : rim m ≤ |(|x|) - loc m|) :
    10005 / 10000 * Δ ≤ |1 - k| := by
  unfold Grazes at g
  by_contra! h
  have hh := norm_le_of_abs_le h.le
  have eq : 2 * ((|x| - loc m) * loc m) - (1 - k) * m =
      (((1 + x ^ 2) * (1 - k) + ((1 + x ^ 2) * k - m)) * (1 - k) + ((1 + x ^ 2) * k - m)) -
        (|x| - loc m) ^ 2 := by
    rw [sub_mul (|x|) (loc m), ← sq (loc m), sub_sq, sq_abs, sq_loc hm]
    ring
  have hm0 : 0 < m := by tiny_linarith
  have e : |2 * ((|x| - loc m) * loc m) - (1 - k) * m| < Δ / 2000 * m :=
    col_abs_lt (mul_pos (div_pos Δ_pos (by norm_num)) hm0).le (by
      rw [eq]
      trop [quad hm x k, hh, g, norm_loc hm, base_norm x,
        norm_add_of_nonneg (abs_nonneg x) (loc_pos hm).le])
  have lt : |2 * ((|x| - loc m) * loc m)| < Δ / 2000 * m + 10005 / 10000 * Δ * m := by
    refine lt_of_le_of_lt (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub ..)) (add_lt_add e ?_)
    rw [abs_mul, abs_of_pos hm0]
    exact mul_lt_mul_of_pos_right h hm0
  rw [abs_mul, abs_mul, abs_of_pos (loc_pos hm), abs_of_pos zero_lt_two] at lt
  have le := mul_le_mul_of_nonneg_right hr (loc_pos hm).le
  rw [rim, span, mul_assoc, div_mul_cancel₀ _ (loc_pos hm).ne'] at le
  rw [div_mul_eq_mul_div, mul_assoc _ Δ] at lt
  tiny_linarith (α := 𝓡)

end Grazes

end PressureFeedback.ShearAmplifier

end

end OAI.MathematicalPhysics.NavierStokes
