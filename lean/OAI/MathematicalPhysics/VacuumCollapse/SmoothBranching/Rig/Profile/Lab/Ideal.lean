module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab.Studio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Frequency cost of narrow-band pulses

Mp3.2 (last paragraph). As in the manuscript, vary the optical axis
arbitrarily while using the same wave. We use a small-power bound instead
of the sharper logarithm, interpolating bounds on the longitudinal
difference frequency in a Schur estimate. Use the cone `L²` norm
to absorb a full inverse `k`.

Then make the long pulse (Gaussian angular mode with a growing cutoff).
Derive the support, symmetry, frequency cost and convergence to a limiting
Green potential. Its identification and the qualitative shape are proved
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section

open EAlg Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

namespace Charge
open scoped Real

def energy (p : Profile) (ξ) := ‖p ξ‖ ^ 2 / rad ξ

def flux (p : Profile) (O : Mat 3 3) (v : ℝ × V 2) : ℝ :=
  if 0 < v.1 then ‖p (mode O v.1 v.2)‖ ^ 2 / v.1 else 0

variable {p : Profile} {O : Mat 3 3}

lemma flux_nonneg (p O v) : 0 ≤ flux p O v := by unfold flux; split <;> positivity

lemma transfer (ho : Ortho O) (p) :
    (Integrable (energy p) ↔ Integrable (flux p O)) ∧
    ∫ ξ, energy p ξ = ∫ v, flux p O v := by
  refine ho.transfer (fun k y h => by simp [flux, h.not_gt]) ?_
  intro ξ hk
  simp [energy, flux, hk, ho.mode_kappa hk]
  have := rad_pos_of_kappa hk
  field_simp

def δ : ℝ := 0.01

lemma mass {L} (hL : 0 < L) :
    (∫ ζ, kernel (2-δ) (2*L) ζ) = L^δ * ∫ ζ, kernel (2-δ) 2 ζ := by
  let K := kernel (2-δ)
  have e ζ : K (2*L) (L • ζ) = L ^ (-(2-δ)) * K 2 ζ := by
    simp [K, kernel, indicator, rad_smul, abs_of_pos hL, mul_comm 2 L, hL,
      Real.mul_rpow hL.le (rad_nonneg ζ)]
  have t := volume.integral_comp_smul (K (2*L)) L
  have dim : Module.finrank ℝ (V 2) = 2 := by simp [V]
  simp only [e, integral_const_mul, dim, abs_of_pos (by positivity : 0 < (L^2)⁻¹),
    smul_eq_mul] at t

  rw [neg_sub, Real.rpow_sub hL, Real.rpow_two, div_eq_inv_mul, mul_assoc] at t
  exact mul_left_cancel₀ (by positivity) t.symm

def width (L : ℝ) := L^(-0.96 : ℝ)

def price (L : ℝ) := 2 * L * width L ^ (1-δ)

lemma price_nonneg {L} (hL : 0 < L) : 0 ≤ price L := by unfold price width; positivity

/-- Narrow radial band. The upper edge is below L for our prescription
(since `k` near L corresponds to temporal frequency near L/2). -/
def Narrow (p : Profile) (L : ℝ) :=
  ∀ ξ η, p ξ ≠ 0 → p η ≠ 0 → rad ξ ≤ L ∧ |rad ξ - rad η| ≤ width L

lemma interpolate {L z b : ℝ} (hL : 0 < L) (hz : 0 < z)
    (h₁ : b ≤ 2*L * width L) (h₂ : b ≤ 2*L * z) :
    b / z^2 ≤ price L * z^(-(2-δ)) := by
  have hw : 0 < width L := by unfold width; positivity
  have h : b ≤ price L * z^δ := by
    rw [price, mul_assoc]
    rcases le_total (width L) z with h | h
    · calc
        _ ≤ 2*L * (width L ^ (1-δ) * width L ^ δ) := by
          rwa [← Real.rpow_add hw, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := by
          have : 0 ≤ δ := by norm_num [δ]
          gcongr
    · calc
        _ ≤ 2*L * (z^(1-δ) * z^δ) := by
          rwa [← Real.rpow_add hz, sub_add_cancel, Real.rpow_one]
        _ ≤ _ := by
          have : 0 ≤ 1-δ := by norm_num [δ]
          gcongr
  rw [neg_sub, Real.rpow_sub hz, Real.rpow_two, ← mul_div_assoc]
  gcongr

variable {L k : ℝ} {ζ y : V 2}

lemma oscillation (ho : Ortho O) (hL : 0 < L) (h : Narrow p L) (hk : 0 < k)
    (h₁ : p (mode O k y) ≠ 0) (h₂ : p (mode O k (y-ζ)) ≠ 0) :
    |beat (ζ, y)| / rad ζ ^ 2 ≤ price L * kernel (2-δ) (2*L) ζ := by
  obtain ⟨a, b⟩ := h _ _ h₁ h₂
  have c := (h _ _ h₂ h₁).1
  rw [ho.rad_mode hk] at a b c
  rw [ho.rad_mode hk, add_sub_add_right_eq_sub] at b
  have hy := (rad_le_shell hk y).trans a
  have hy' := (rad_le_shell hk _).trans c
  have hz : rad ζ ≤ 2*L := by
    have t := rad_sub_le y (y-ζ)
    rw [sub_sub_cancel] at t; linarith
  rcases (rad_nonneg ζ).eq_or_lt with he | hpos
  · rw [← he]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
    exact mul_nonneg (price_nonneg hL) (kernel_nonneg ..)
  rw [kernel, indicator_of_mem (show ζ ∈ {ζ | rad ζ ≤ 2*L} from hz)]
  apply interpolate hL hpos
  · have e : beat (ζ, y) = k * (slow k y - slow k (y-ζ)) := by
      dsimp [beat, slow]; field_simp
    rw [e, abs_mul, abs_of_pos hk]
    exact mul_le_mul (by linarith [slow_nonneg hk y]) b (abs_nonneg _) (by positivity)
  · refine (bounds_beat _ _).2.trans ?_
    rw [mul_comm (2*L), mul_div_assoc]
    gcongr; linarith

lemma envelope (ho : Ortho O) (hL : 0 < L) (h : Narrow p L) (i j k ζ y) :
    ‖symbol [0] (pitch (·⁻¹) (k, ζ, y)) * density (screen p O i j) (k, ζ, y)‖ ≤
      128 * (price L * kernel (2-δ) (2*L) ζ) * (flux p O (k, y) + flux p O (k, y-ζ)) := by
  have hn : 0 ≤ price L * kernel (2-δ) (2*L) ζ :=
    mul_nonneg (price_nonneg hL) (kernel_nonneg ..)
  have ht := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) hn)
    (add_nonneg (flux_nonneg p O (k, y)) (flux_nonneg p O (k, y-ζ)))
  by_cases h₁ : screen p O i j k y = 0
  · simpa [density, product, h₁] using ht
  by_cases h₂ : screen p O i j k (y-ζ) = 0
  · simpa [density, product, h₂] using ht
  obtain ⟨hk, hp⟩ := screen_support h₁
  have hb := oscillation ho hL h hk hp (screen_support h₂).2
  simp [symbol, pitch, density, product, abs_of_pos hk]

  let A v := ‖screen p O i j k v‖
  let P v := ‖p (mode O k v)‖
  have am : A y * A (y-ζ) ≤ 128 * (P y ^ 2 + P (y-ζ) ^ 2) := by
    refine (mul_le_mul (show A y ≤ 16 * P y from norm_screen ho ..)
      (show A (y-ζ) ≤ 16 * P (y-ζ) from norm_screen ho ..)
      (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).trans ?_
    linarith only [sq_nonneg (P y - P (y-ζ))]
  rw [mul_assoc, mul_div_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul am hb (by positivity) (by positivity))
    (inv_nonneg.mpr hk.le)).trans ?_
  simp only [flux, hk, ite_true, P]
  rw [← add_div, div_eq_inv_mul, mul_left_comm _ k⁻¹, mul_right_comm (128:ℝ)]

lemma schur {f : Trio → ℝ} {g : V 2 → ℝ} {u : ℝ × V 2 → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hu : Integrable u)
    (h : ∀ k ζ y, f (k, ζ, y) ≤ g ζ * (u (k, y) + u (k, y-ζ))) :
    (∫ x, f x) ≤ ((∫ ζ, g ζ) * 2) * ∫ v, u v := by
  rw [show (∫ x, f x) = _ from integral_prod _ hf,
      show (∫ x, u x) = _ from integral_prod _ hu, ← integral_const_mul]
  apply integral_mono_ae hf.integral_prod_left (hu.integral_prod_left.const_mul _)
  filter_upwards [hf.prod_right_ae, hu.prod_right_ae] with k hk hu'
  refine (integral_prod _ hk).le.trans ?_
  rw [mul_assoc, ← integral_mul_const]
  apply integral_mono_ae hk.integral_prod_left (hg.mul_const _)
  filter_upwards [hk.prod_right_ae] with ζ hζ
  let r y := u (k, y)
  have hr : Integrable (fun y => r (y-ζ)) := hu'.comp_sub_right ζ
  refine (integral_mono hζ ((hu'.add hr).const_mul (g ζ)) (h k ζ)).trans ?_
  change ∫ y, g ζ * (r y + r (y-ζ)) ≤ _
  rw [integral_const_mul, integral_add hu' hr, integral_sub_right_eq_self,
    two_mul]

def unitCost (L : ℝ) :=
  128 * (price L * (L^δ * ∫ ζ, kernel (2-δ) 2 ζ)) * 2

lemma unitCost_nonneg (hL : 0 < L) : 0 ≤ unitCost L := by
  have := price_nonneg hL
  have hk : 0 ≤ ∫ ζ, kernel (2-δ) 2 ζ := integral_nonneg (kernel_nonneg _ _)
  unfold unitCost; positivity

lemma green_bound (hp : p.Good) (hi : Integrable (energy p))
    (ho : Ortho O) (hL : 0 < L) (h : Narrow p L) (i j x) :
    |pds [0] (green (·⁻¹) (screen p O i j)) x| ≤ unitCost L * ∫ ξ, energy p ξ := by
  have t := (valid_screen hp ho i j).pds (l := [0]) (by decide) x
  rw [t.value]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  have hk := (integrable_kernel (a := 2-δ) (by norm_num [δ]) (by norm_num [δ]) (2*L))
  refine (schur t.integrable.norm ((hk.const_mul (price L)).const_mul 128)
    ((transfer ho p).1.mp hi) ?_).trans ?_
  · intro k ζ y
    rw [norm_mul, norm_cis, one_mul]
    exact envelope ho hL h i j k ζ y
  · rw [integral_const_mul, integral_const_mul, mass hL, (transfer ho p).2]
    exact le_rfl

lemma cost_bound (hp : p.Good) (hi : Integrable (energy p))
    (hL : 0 < L) (h : Narrow p L) {n} (hu : rad n = 1) (z) :
    |pd 0 (p.phi n) z| ≤ 4 * (π * (unitCost L * ∫ ξ, energy p ξ)) := by
  obtain ⟨O, ho, rfl⟩ := exists_frame hu
  have hd := ((cd_plane hp ho).differentiable (by decide) (project O z)).hasFDerivAt
  rw [phi_plane hp ho]
  change |pd 0 (plane p O ∘ project O) z| ≤ _
  rw [pd, (hd.comp z (project O).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ← tx_single_zero, project_apply O (tx 1 0), tx_zero, sp_tx,
    dotProduct_zero, Matrix.mulVec_zero, sp_zero, sub_zero, tx_single_zero]
  change |pds [0] (plane p O) (project O z)| ≤ _
  rw [pds_plane hp ho]
  let B := π * (unitCost L * ∫ ξ, energy p ξ)
  have sum {f : Fin 2 → ℝ} {a} (hf : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ 2*a := by
    rw [Fin.sum_univ_two, two_mul]
    exact (abs_add_le ..).trans (add_le_add (hf _) (hf _))
  rw [show (4:ℝ) * B = 2 * (2 * B) by ring]
  refine sum fun i => sum fun j => ?_
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (green_bound hp hi ho hL h i j _) Real.pi_pos.le

lemma eventually_scale (a b C : ℝ) (h : a < b) :
    ∀ᶠ L in atTop, C * L^a ≤ L^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C)] with L hL h
  rw [Real.rpow_sub hL] at h
  exact (le_div_iff₀ (by positivity)).mp h

lemma absorb (C : ℝ) :
    ∀ᶠ L in atTop, 4 * (π * (unitCost L * (C / L))) ≤ L^(-0.9 : ℝ) := by
  let K := 4 * (π * 128 * 2 * 2 * C) * ∫ ζ, kernel (2-δ) 2 ζ
  filter_upwards [eventually_gt_atTop 0,
    eventually_scale (-0.96 * (1-δ) + δ) (-0.9) K (by norm_num [δ])] with L hL h
  refine (le_of_eq ?_).trans h
  rw [unitCost, price, width, Real.rpow_add hL, Real.rpow_mul hL.le]
  unfold K; field_simp

/-- The uniform frequency bound, with slack. -/
lemma charge (C : ℝ) :
    ∀ᶠ L in atTop, ∀ p : Profile, p.Good → Narrow p L → Integrable (energy p) →
      (∫ ξ, energy p ξ) ≤ C/L →
      ∀ n, rad n = 1 → ∀ z, |pd 0 (p.phi n) z| ≤ L^(-0.9 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, absorb C] with L hL h
  intro p hp hn hi hc n hu z
  refine (cost_bound hp hi hL hn hu z).trans ((le_trans ?_ h))
  have := unitCost_nonneg hL
  gcongr

end Charge

namespace LongShot
open scoped Real ComplexConjugate

def spin (y : V 2) : ℂ := y 0 + y 1 * Complex.I

lemma spin_sq (y) : ‖spin y‖ ^ 2 = rad y ^ 2 := by
  rw [Complex.sq_norm, spin, Complex.normSq_add_mul_I, rad_sq]; simp [dotProduct, sq]

def gain : ℝ := (√((2*π)^3 * exposure))⁻¹

lemma gain_pos : 0 < gain := by have := exposure_pos; unfold gain; positivity

lemma calibrated : (2*π)^3 * exposure * gain^2 = 1 := by
  have := exposure_pos
  rw [gain, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

def model (y : V 2) : ℂ := (gain:ℂ) * (spin y ^ 2 * (Real.exp (-(rad y ^ 2) / 2) : ℂ))

lemma cd_sq : ContDiff ℝ ∞ (fun y : V 2 => rad y ^ 2) := by
  simp_rw [rad_sq, dotProduct]; fun_prop

lemma cd_cast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff

lemma cd_spin : ContDiff ℝ ∞ spin :=
  (cd_cast.comp (contDiff_apply ..)).add ((cd_cast.comp (contDiff_apply ..)).mul contDiff_const)

lemma cd_model : ContDiff ℝ ∞ model :=
  contDiff_const.mul ((cd_spin.pow 2).mul (cd_cast.comp (cd_sq.neg.div_const 2).exp))

lemma model_norm (y) : ‖model y‖ = gain * (rad y ^ 2 * Real.exp (-(rad y ^ 2) / 2)) := by
  rw [model, norm_mul, norm_mul, norm_pow, spin_sq, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg gain_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma model_turn (y) : model (quarter y) = -model y := by
  have e : spin (quarter y) = Complex.I * spin y := by
    simp [quarter, spin, mul_add, mul_left_comm Complex.I]
    ring
  simp [model, e, mul_pow, rad_quarter]

lemma tame_gaussian : Tame (fun y => Real.exp (-(1/4) * rad y ^ 2)) where
  nonneg _ := (Real.exp_pos _).le
  bound := ⟨1, fun _ => Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))⟩
  int := by
    simp_rw [rad_sq, dotProduct, ← sq, Finset.mul_sum, Real.exp_sum]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4))

def poly (n : ℕ) (y : V 2) :=
  (1 + rad y ^ 2 / 4)^n * Real.exp (-(rad y ^ 2)/2)

lemma poly_bound (n y) :
    poly n y ≤ n.factorial * Real.exp 1 * Real.exp (-(1/4) * rad y ^ 2) := by
  have h := (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp
    (1 + rad y ^ 2 / 4) (by positivity) n)
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

lemma tame_poly (n : ℕ) {C : ℝ} (hC : 0 ≤ C) : Tame (fun y => C * poly n y) := by
  have hc : Continuous (poly n) :=
    ((continuous_const.add (cd_sq.continuous.div_const 4)).pow n).mul
      (cd_sq.neg.div_const 2).exp.continuous
  obtain ⟨M, hM⟩ := tame_gaussian.bound
  have hp y : 0 ≤ poly n y := by unfold poly; positivity

  exact
    { nonneg := fun y => mul_nonneg hC (hp y)
      bound := ⟨_, fun y => mul_le_mul_of_nonneg_left ((poly_bound n y).trans
        (mul_le_mul_of_nonneg_left (hM y) (by positivity))) hC⟩
      int := ((tame_gaussian.int.const_mul _).mono' hc.aestronglyMeasurable
        (.of_forall fun y => by rw [Real.norm_of_nonneg (hp y)]; exact poly_bound n y)).const_mul C }

def envelope (n : ℕ) (y : V 2) := (20^n * gain * 4) * poly (n+1) y

lemma tame (n) : Tame (envelope n) := tame_poly _ (by have := gain_pos; positivity)

lemma bound_model (n : ℕ) {t : ℝ} (ht : 1/4 ≤ t) (y) :
    cost t y ^ n * ‖model y‖ ≤ envelope n y := by
  let a := 1 + rad y ^ 2 / 4
  have ht' : 0 < t := by linarith
  have hc : cost t y ≤ 20 * a := by
    have h : rad y^2/t ≤ rad y^2/(1/4) := by gcongr
    unfold cost a; linarith [sq_nonneg (rad y - 1/2)]
  have hr : rad y^2 ≤ 4*a := by unfold a; linarith
  have hc' := zero_le_one.trans (one_le_cost ht' y)
  have := gain_pos
  rw [model_norm]
  apply le_trans (b := (20*a)^n * (gain * ((4*a) * Real.exp (-(rad y ^ 2)/2))))
  · gcongr
  · rw [envelope, poly, pow_succ _ n, mul_pow]
    exact le_of_eq (by dsimp [a]; ac_rfl)

lemma model_major (y) : ‖model y‖ ≤ envelope 0 y := by
  simpa using bound_model 0 (le_rfl : (1:ℝ)/4 ≤ _) y

def pack (f : V 2 → ℂ) : Sheet := fun t y => shutter t • f y

lemma cd_pack {f} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (pack f)) :=
  (shutter.contDiff.comp contDiff_fst).smul (hf.comp contDiff_snd)

lemma pack_nonzero {f t y} (h : pack f t y ≠ 0) : t ∈ Icc (1/4) 1 ∧ f y ≠ 0 := by
  obtain ⟨ht, hf⟩ := smul_ne_zero_iff.mp h
  refine ⟨⟨?_, (shutter_mem ht).2⟩, hf⟩
  change t ∈ Function.support shutter at ht
  rw [shutter.support_eq, Metric.mem_ball, Real.dist_eq] at ht
  change |_ - _| < 1/4 at ht
  linarith [(abs_lt.mp ht).1]

lemma guard {f} (hf : ContDiff ℝ ∞ f) (hb : ∀ y, ‖f y‖ ≤ ‖model y‖)
    {r : ℝ → ℝ} (hm : Measurable r) (hr : ∀ t, 0 < t → |r t| ≤ 1) :
    Guard 1 envelope r (pack f) where
  slope := hm
  meas := (cd_pack hf).continuous.measurable
  band t y h := by
    obtain ⟨⟨a, b⟩, _⟩ := pack_nonzero h
    have ht : 0 < t := by linarith
    exact ⟨⟨ht, b⟩, (hr t ht).trans (one_le_inv₀ ht |>.mpr b)⟩
  tame := tame
  weight n t y h := by
    have ht := (pack_nonzero h).1.1
    rw [pack, norm_smul, Real.norm_of_nonneg shutter.nonneg]
    refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
      (norm_nonneg _) shutter.le_one).trans (hb y)) ?_) (bound_model n ht y)
    exact pow_nonneg (zero_le_one.trans (one_le_cost (by linarith) y)) _

lemma final_guard : Guard 1 envelope 1 (pack model) :=
  guard cd_model (fun _ => le_rfl) measurable_const (by simp)

def target (x : V 3) := 2 * π * green 1 (pack model) x

lemma target_zero : target 0 = 0 := by rw [target, green_origin, mul_zero]

lemma cd_target : ContDiff ℝ ∞ target := contDiff_const.mul final_guard.valid.smooth

local instance cocompact_count : (cocompact (V 3)).IsCountablyGenerated := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
  infer_instance

lemma escape : Tendsto (fun x : V 3 => ‖x‖) (cocompact _) atTop := by
  rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
  exact tendsto_id

lemma target_decay : Tendsto (fderiv ℝ target) (cocompact _) (𝓝 0) :=
  (((final_guard.converges (.of_forall fun _ => final_guard)
    (.of_forall fun _ => ⟨one_ne_zero, tendsto_const_nhds⟩) (fun _ _ => tendsto_const_nhds)).drops
    (x := id) escape).mul (2*π)).grad

def spot : ContDiffBump (0:ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def area (L : ℝ) := L ^ (0.01 : ℝ)

def stencil (L : ℝ) (y : V 2) := spot (rad y ^ 2 / area L) • model y

lemma cd_stencil (L) : ContDiff ℝ ∞ (stencil L) :=
  (spot.contDiff.comp (cd_sq.div_const _)).smul cd_model

lemma stencil_bound (L y) : ‖stencil L y‖ ≤ ‖model y‖ := by
  rw [stencil, norm_smul, Real.norm_of_nonneg spot.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) spot.le_one

variable {L : ℝ}

lemma area_pos (hL : 0 < L) : 0 < area L := by unfold area; positivity

lemma stencil_support (hL : 0 < L) {y} (h : stencil L y ≠ 0) : rad y ^ 2 ≤ area L := by
  have t : rad y ^ 2 / area L ∈ Function.support spot := (smul_ne_zero_iff.mp h).1
  rw [spot.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at t
  exact (div_le_one (area_pos hL)).mp (abs_lt.mp t).2.le

lemma stencil_lim (y) : Tendsto (fun L => stencil L y) atTop (𝓝 (model y)) := by
  have a : Tendsto area atTop atTop := tendsto_rpow_atTop (by norm_num)
  have b := (spot.continuous.tendsto 0).comp (tendsto_const_nhds.div_atTop a)
    (f := fun L => rad y ^ 2 / area L)
  rw [spot.one_of_mem_closedBall (Metric.mem_closedBall_self spot.rIn_pos.le)] at b
  have t := b.smul (tendsto_const_nhds (x := model y))
  rw [one_smul] at t; exact t

def offset (L t : ℝ) := L + t / L
def dispersion (L t) := L / offset L t

lemma dispersion_lim (t) : Tendsto (fun L => dispersion L t) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => (1+t/L/L)⁻¹) atTop (𝓝 (1+0)⁻¹) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).div_atTop tendsto_id |>.const_add 1).inv₀
      (by norm_num)
  rw [add_zero, inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  unfold dispersion offset
  rw [← inv_div (L + t / L) L, add_div, div_self hL.ne']

lemma pre_guard (hL : 0 < L) : Guard 1 envelope (dispersion L) (pack (stencil L)) := by
  refine guard (cd_stencil L) (stencil_bound L)
    (measurable_const.div (measurable_const.add (measurable_id.div_const _))) ?_
  intro t ht
  have h : L < offset L t := lt_add_of_pos_right _ (by positivity)
  rw [dispersion, abs_of_pos (div_pos hL (hL.trans h)), div_le_one (hL.trans h)]
  exact h.le

lemma approach {I : Type} {l : Filter I} {g : I → ℝ} (hg : Tendsto g l atTop) :
    Converges l 1 (pack model) (fun i => dispersion (g i)) (fun i => pack (stencil (g i))) :=
  final_guard.converges ((hg.eventually (eventually_gt_atTop 0)).mono fun _ => pre_guard)
    (.of_forall fun t => ⟨one_ne_zero, (dispersion_lim t).comp hg⟩)
    (fun _ y => tendsto_const_nhds.smul ((stencil_lim y).comp hg))

/-! ## The actual pulse -/

def time (L k : ℝ) := L * (k-L)

lemma time_offset (hL : 0 < L) (t) : time L (offset L t) = t := by
  rw [time, offset, add_sub_cancel_left, mul_div_cancel₀ _ hL.ne']

def source (L : ℝ) : Sheet := fun k y => √L • pack (stencil L) (time L k) y
def shot (L : ℝ) := beam (source L)

lemma cd_source (L) : ContDiff ℝ ∞ (Function.uncurry (source L)) :=
  (contDiff_const (c := √L)).smul ((cd_pack (cd_stencil L)).comp
    (((contDiff_const (c := L)).mul (contDiff_fst.sub (contDiff_const (c := L)))).prodMk contDiff_snd))

lemma source_support (hL : 0 < L) {k y} (h : source L k y ≠ 0) :
    k ∈ Icc L (L + 1/L) ∧ rad y ^ 2 ≤ area L := by
  obtain ⟨⟨a, b⟩, hs⟩ := pack_nonzero (smul_ne_zero_iff.mp h).2
  refine ⟨⟨?_, ?_⟩, stencil_support hL hs⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (le_trans (by norm_num) a) hL)
  · exact (sub_le_iff_le_add'.mp ((le_div_iff₀' hL).mpr b))

lemma pass (hL : 0 < L) : Pass (source L) := by
  refine ⟨cd_source _, L, hL, max (L+1/L) (√(area L)), ?_⟩
  intro k y h
  obtain ⟨⟨a, b⟩, c⟩ := source_support hL h
  exact ⟨⟨a, b.trans (le_max_left ..)⟩,
    (Real.le_sqrt_of_sq_le c).trans (le_max_right ..)⟩

lemma quarter_shot (L) : (shot L).Quarter :=
  quarter_beam (fun k y => by rw [source, source, pack, pack, stencil, stencil,
    model_turn, rad_quarter, smul_neg, smul_neg, smul_neg])

lemma cap_ratio {L} (hL : 0 < L) : area L / L = L ^ (-0.99 : ℝ) := by
  rw [show (-0.99 : ℝ) = 0.01 - 1 by norm_num, Real.rpow_sub hL, Real.rpow_one, area]

lemma area_one (hL : 1 ≤ L) : 1 ≤ area L := Real.one_le_rpow hL (by norm_num)

lemma support {s} (hs : s ∈ 𝓝 (-axis)) : ∀ᶠ L in atTop, (shot L).Support s := by
  rw [← aim_zero] at hs
  obtain ⟨ε, hε, inc⟩ := Metric.mem_nhds_iff.mp ((continuous_aim.tendsto 0).eventually hs)
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.99)).eventually
    (gt_mem_nhds hε)] with L hL h
  have hp := zero_lt_one.trans_le hL
  apply (pass hp).support
  intro k y hn
  obtain ⟨⟨a, b⟩, c⟩ := source_support hp hn
  have hk := hp.trans_le a
  rw [dir_mode hk]
  apply inc
  rw [Metric.mem_ball, dist_zero_right]
  refine (norm_le_rad _).trans_lt (lt_of_le_of_lt ?_ h)
  rw [rad_smul, abs_of_pos (inv_pos.mpr hk), ← div_eq_inv_mul, ← cap_ratio hp]
  exact div_le_div₀ (by linarith [area_one hL]) (by
    linarith [area_one hL, sq_nonneg (rad y - 1)]) hp a

lemma shell (hL : 1 ≤ L) {ξ} (hn : shot L ξ ≠ 0) :
    rad ξ ∈ Icc (L/2) (L/2 + area L / L) := by
  have hp := zero_lt_one.trans_le hL
  obtain ⟨⟨a, b⟩, c⟩ := source_support hp (beam_nonzero hn)
  have hk := hp.trans_le a
  rw [← Ortho.one.mode_kappa hk, Ortho.one.rad_mode hk]
  constructor
  · linarith [slow_nonneg hk (perp 1 ξ)]
  · have t := div_le_div₀ (area_pos hp).le c (by positivity)
      (show 2*L ≤ 2*kappa 1 ξ by gcongr)
    rw [mul_comm 2 L, ← div_div _ L 2] at t
    have u : 1/L ≤ area L / L := by gcongr; exact area_one hL
    rw [slow]; linarith

lemma narrow : ∀ᶠ L in atTop, Charge.Narrow (shot L) L := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
  have h1 : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le h1
  intro ξ η hξ hη
  obtain ⟨a, b⟩ := shell h1 hξ
  obtain ⟨c, d⟩ := shell h1 hη
  rw [cap_ratio hp] at b d
  constructor
  · exact b.trans ((add_le_add le_rfl
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))).trans (by linarith only [hL]))
  · refine (abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add'.mpr (b.trans (add_le_add c le_rfl)),
       sub_le_iff_le_add'.mpr (d.trans (add_le_add a le_rfl))⟩).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma time_integral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hL : 0 < L) (g : ℝ → F) :
    (∫ k, g (time L k)) = L⁻¹ • ∫ t, g t := by
  refine (integral_sub_right_eq_self (fun k => g (L * k)) L).trans ?_
  simpa [abs_of_pos hL] using volume.integral_comp_smul g L

lemma flux_bound (hL : 0 < L) (k y) :
    Charge.flux (shot L) 1 (k, y) ≤ shutter (time L k)^2 * (4 * envelope 0 y ^ 2) := by
  unfold Charge.flux
  dsimp only
  split
  case isFalse => positivity
  rename_i hk
  have h := (pass hL).norm_le (mode 1 k y)
  rw [Ortho.one.kappa_mode hk, Ortho.one.perp_mode] at h
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) hk.le).trans ?_
  by_cases he : source L k y = 0
  · rw [he, norm_zero, mul_zero, zero_pow (by decide), zero_div]; positivity
  refine (div_le_div_of_nonneg_left (sq_nonneg _) hL (source_support hL he).1.1).trans ?_
  rw [source, pack, norm_smul, norm_smul, Real.norm_of_nonneg shutter.nonneg,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, Real.sq_sqrt hL.le,
    mul_left_comm _ L, mul_div_cancel_left₀ _ hL.ne', mul_pow, mul_left_comm]
  norm_num
  gcongr
  exact (stencil_bound L y).trans (model_major y)

def total := exposure * ∫ y, 4 * envelope 0 y ^ 2

lemma energy (hL : 0 < L) :
    Integrable (Charge.energy (shot L)) ∧
    (∫ ξ, Charge.energy (shot L) ξ) ≤ total/L := by
  rw [(Charge.transfer Ortho.one _).1, (Charge.transfer Ortho.one _).2]
  have hi : Integrable (fun k => shutter (time L k)^2) :=
    ((integrable_comp_mul_left_iff _ hL.ne').mpr integrable_shutter).comp_sub_right _
  have hj : Integrable (fun y => 4 * envelope 0 y ^ 2) := by
    obtain ⟨C, hC⟩ := (tame 0).bound
    simp_rw [sq]
    exact ((tame 0).int.bdd_mul (tame 0).int.1 (.of_forall fun y => by
      rw [Real.norm_of_nonneg ((tame 0).nonneg y)]; exact hC y)).const_mul _
  have hm : Measurable (Charge.flux (shot L) 1) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (((((pass hL).good.cd.continuous.measurable.comp (measurable_mode 1)).norm).pow_const
        _).div measurable_fst) measurable_const
  have hf := (hi.mul_prod hj).mono' hm.aestronglyMeasurable (.of_forall fun p => by
    rw [Real.norm_of_nonneg (Charge.flux_nonneg ..)]; exact flux_bound hL p.1 p.2)
  refine ⟨hf, (integral_mono hf (hi.mul_prod hj) (fun p => flux_bound hL ..)).trans_eq ?_⟩
  refine (integral_prod_mul (fun k => shutter (time L k)^2) (fun y => 4 * envelope 0 y ^ 2)).trans ?_
  rw [time_integral hL (fun t => shutter t ^ 2), smul_eq_mul, mul_assoc]
  exact (div_eq_inv_mul _ _).symm

lemma rescale {f g : Trio → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hL : 0 < L) (e : ∀ k v, f (k, v) = L • g (time L k, v)) :
    ∫ x, f x = ∫ x, g x := by
  refine (integral_prod _ hf).trans (Eq.trans ?_ (integral_prod _ hg).symm)
  simp_rw [e, integral_smul]
  rw [time_integral hL (fun k => ∫ v, g (k, v)), smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

def image (L : ℝ) (x : V 3) :=
  2 * π * green (dispersion L) (pack (stencil L)) x

lemma rescaled (hL : 0 < L) : (shot L).stretched L = image L := by
  funext x
  rw [stretched, shot, (pass hL).slice_beam, image]
  refine congrArg (fun z : ℂ => 2 * π * z.re) ?_
  apply rescale ((pass hL).valid.integrable _) ((pre_guard hL).valid.integrable _) hL
  intro k v
  have ep : pitch (·⁻¹) (k, v) ⬝ᵥ tx (L * x 0) (sp x) =
      pitch (dispersion L) (time L k, v) ⬝ᵥ x := by
    conv => rhs; rw [← tx_sp x]
    have h : offset L (time L k) = k := by rw [offset, time, mul_div_cancel_left₀ _ hL.ne',
      add_sub_cancel]
    rw [pitch, pitch, Pulse.tx_dot, Pulse.tx_dot]
    dsimp only [dispersion]; rw [h]; ring
  have es : (↑(√L) : ℂ)^2 = L := by exact_mod_cast Real.sq_sqrt hL.le
  rw [ep]
  simp [density, product, source]

  rw [← es]; ring

theorem realize (ideal : Ideal) (e : ideal.F = target) : Nonempty Long := by
  refine ⟨{ ideal with
    p := shot
    good := (eventually_gt_atTop 0).mono fun _ hL => (pass hL).good
    quarter := .of_forall quarter_shot
    support := fun _ => support
    tends := ?_
    decay := ?_
    charge := ?_ }⟩
  · intro y
    rw [e]
    have t : TendsCAt ∞ atTop image target y :=
      (tendsCAt_const tendsto_const_nhds).mul ((approach tendsto_id).tends y)
    refine t.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0)] with _ hL
    rw [rescaled hL]
  · intro k
    have h : Drops ((atTop : Filter ℝ) ×ˢ cocompact (V 3)) (fun v => image v.1) Prod.snd :=
      ((approach tendsto_fst).drops (escape.comp tendsto_snd)).mul (2*π)
    apply tendsto_order.2
    refine ⟨fun b hb => .of_forall fun _ => hb.trans_le (jnorm_nonneg ..), ?_⟩
    intro b hb
    filter_upwards [h.small k (half_pos hb), tendsto_fst.eventually (eventually_gt_atTop 0)]
      with v hv hL
    rw [rescaled hL]
    exact hv.trans_lt (half_lt_self hb)
  · filter_upwards [eventually_gt_atTop 0, narrow, Charge.charge total] with L hL hn h
    exact h _ (pass hL).good hn (energy hL).1 (energy hL).2

end LongShot

end

/-!
# The limit profile

Identification by Poisson uniqueness as in Mp3.
-/

section

open EAlg Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

namespace LongShot
open SmoothBranching.Extensions

open scoped Real

def base (w : ℝ) := 1 + w^2

lemma base_one (w) : 1 ≤ base w := le_add_of_nonneg_right (sq_nonneg _)
lemma base_pos (w) : 0 < base w := zero_lt_one.trans_le (base_one _)

def radius (w : ℝ) (x : V 2) := rad x ^ 2 / base w

namespace Gaussian

/-! Differentiate the complex Gaussian integral twice in the
null direction `(1, i)`. The contracted square of the shifted
frequency is only affine in the shift parameter. -/

open scoped ComplexConjugate

def rate (w : ℝ) : ℂ := 1 - Complex.I * w

lemma rate_sq (w) : ‖rate w‖ ^ 2 = base w := by
  rw [Complex.sq_norm]
  simp [rate, Complex.normSq_apply, base, sq]

lemma spin_norm (y) : ‖spin y‖ = rad y :=
  (sq_eq_sq₀ (norm_nonneg _) (rad_nonneg _)).mp (spin_sq y)

def integrand (w : ℝ) (x : V 2) (t : ℝ) (y : V 2) :=
  Complex.exp (-(rate w / 2) * rad y ^ 2 + Complex.I * (x ⬝ᵥ y) + t * spin y)

def answer (w : ℝ) (x : V 2) (t : ℝ) :=
  2 * π / rate w * Complex.exp
    (-((rad x : ℂ)^2) / (2 * rate w) + t * (Complex.I * spin x / rate w))

variable (w : ℝ) (x : V 2)

lemma rad_two (y : V 2) :
    (rad y : ℂ)^2 = (y 0 : ℂ)^2 + (y 1 : ℂ)^2 := by
  norm_cast
  rw [rad_sq]
  simp [dotProduct, sq]

lemma answer_eq (t : ℝ) : ∫ y, integrand w x t y = answer w x t := by
  let c : Fin 2 → ℂ := ![Complex.I * (x 0) + t, Complex.I * (x 1) + t * Complex.I]
  have hb : 0 < (rate w / 2).re := by simp [rate]
  refine (integral_congr_ae (.of_forall ?_)).trans
    ((GaussianFourier.integral_cexp_neg_mul_sum_add hb c).trans ?_)
  · intro y
    unfold integrand
    apply congrArg Complex.exp
    rw [rad_two]
    simp [c, spin, dotProduct]; ring
  · have e : (∑ i, (c i)^2) = -((rad x : ℂ)^2) + 2 * t * (Complex.I * spin x) := by
      rw [rad_two]
      simp [c, spin, add_sq, mul_pow]
      ring
    rw [answer, e, show (↑(Fintype.card (Fin 2)):ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
    refine congrArg₂ _ ?_ (congrArg Complex.exp ?_) <;> ring

lemma derivative (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a+t*b)) (Complex.exp (a+t*b)*b) t := by
  apply HasDerivAt.cexp
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const b).const_add a

lemma answer_deriv (t) :
    HasDerivAt (answer w x) (answer w x t * (Complex.I * spin x / rate w)) t := by
  unfold answer
  rw [mul_assoc]
  exact (derivative _ _ t).const_mul _

def moment (n : ℕ) (t : ℝ) (y : V 2) := integrand w x t y * spin y ^ n

lemma moment_continuous (n t) : Continuous (moment w x n t) := by
  have := cd_spin.continuous
  have := continuous_rad (n := 2)
  unfold moment integrand
  fun_prop

lemma bound (n t y) {a} (ht : |t| ≤ a) :
    ‖moment w x n t y‖ ≤ n.factorial * Real.exp ((a+1)^2) * Real.exp (-(1/4) * rad y ^ 2) := by
  have h : (↑t * spin y).re ≤ a * rad y :=
    (Complex.re_le_norm _).trans (by
      rw [norm_mul, spin_norm, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (rad_nonneg _))
  have e : (-(rate w / 2) * (rad y : ℂ)^2 + Complex.I * (x ⬝ᵥ y)).re = -(rad y ^ 2)/2 := by
    simp [rate, sq]; ring
  rw [moment, norm_mul, norm_pow, spin_norm, integrand, Complex.norm_exp, Complex.add_re, e]
  refine (mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mp
    (Real.pow_div_factorial_le_exp _ (rad_nonneg y) n)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (n.factorial:ℝ) (Real.exp ((a+1)^2)),
    ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [sq_nonneg (a+1-rad y/2)]

lemma moment_deriv (n t y) :
    HasDerivAt (fun t => moment w x n t y) (moment w x (n+1) t y) t := by
  rw [moment, pow_succ', ← mul_assoc]
  exact (derivative _ _ t).mul_const _

lemma moment_int (n t) : Integrable (moment w x n t) :=
  (tame_gaussian.int.const_mul _).mono' (moment_continuous ..).aestronglyMeasurable
    (.of_forall (fun y => bound w x n t y le_rfl))

lemma differentiate (n t) :
    HasDerivAt (fun t => ∫ y, moment w x n t y) (∫ y, moment w x (n+1) t y) t := by
  have s : {u | |u| ≤ |t| + 1} ∈ 𝓝 t :=
    (continuous_abs.tendsto t).eventually (ge_mem_nhds (lt_add_one _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le s
    (.of_forall fun t => (moment_int w x n t).1)
    (moment_int w x n t)
    (F' := moment w x (n+1)) (moment_int ..).1
    (.of_forall fun y u hu => bound w x (n+1) u y hu)
    (tame_gaussian.int.const_mul _)
    (.of_forall fun y u _ => moment_deriv w x n u y)).2

lemma moment_value (n : ℕ) :
    (fun t => ∫ y, moment w x n t y) = fun t => answer w x t * (Complex.I*spin x / rate w)^n := by
  induction n with
  | zero => funext t; simpa [moment] using answer_eq w x t
  | succ n ih =>
    funext t
    have h := differentiate w x n t
    rw [ih] at h
    rw [pow_succ', ← mul_assoc]
    exact h.unique ((answer_deriv w x t).mul_const _)

lemma answer_sq : ‖answer w x 0‖ ^ 2 =
    (2 * π)^2 / base w * Real.exp (-radius w x) := by
  have e : (-((rad x : ℂ)^2) / (2 * rate w)).re = -radius w x / 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, rate_sq]
    simp [rate, sq, radius]; ring
  rw [answer, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, mul_pow, Complex.norm_exp, e, sq (Real.exp _),
    ← Real.exp_add, add_halves, norm_div, div_pow, rate_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

lemma integral_sq : ‖∫ y, moment w x 2 0 y‖ ^ 2 =
    (2 * π)^2 * (radius w x ^ 2 * Real.exp (-radius w x) / base w) := by
  rw [congrFun (moment_value w x 2) 0, norm_mul, mul_pow, answer_sq,
    norm_pow, norm_div, norm_mul, Complex.norm_I, one_mul, div_pow, spin_sq, rate_sq]
  rw [← radius]
  ring

lemma phase_eq (t : ℝ) (y) :
    cis (tx (1 * (rad y ^ 2 / 2)) y ⬝ᵥ tx w x) * pack model t y =
      (↑(shutter t) * ↑gain) * moment w x 2 0 y := by
  have e : integrand w x 0 y =
      cis (tx (1 * (rad y ^ 2 / 2)) y ⬝ᵥ tx w x) * (Real.exp (-(rad y ^ 2)/2) : ℂ) := by
    rw [cis, Pulse.tx_dot, dotProduct_comm y x, Complex.ofReal_exp, ← Complex.exp_add, integrand]
    apply congrArg Complex.exp
    unfold rate; push_cast; ring
  rw [pack, model, moment, e, Complex.real_smul]
  ac_rfl

end Gaussian

lemma target_poisson (w x) :
    -transverse target (tx w x) =
      radius w x ^ 2 * Real.exp (-radius w x) / base w := by
  have h (t) :
      ‖∫ y, cis (tx ((1 : ℝ → ℝ) t * (rad y ^ 2 / 2)) y ⬝ᵥ tx w x) * pack model t y‖ ^ 2 =
        shutter t ^ 2 * (gain ^ 2 * ((2*π)^2 *
          (radius w x ^ 2 * Real.exp (-radius w x) / base w))) := by
    simp_rw [Pi.one_apply, Gaussian.phase_eq]
    rw [integral_const_mul, norm_mul, mul_pow, Gaussian.integral_sq, norm_mul, mul_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg gain_pos.le,
      Real.norm_of_nonneg shutter.nonneg, mul_assoc]
  have e : transverse target (tx w x) =
      2 * π * transverse (green 1 (pack model)) (tx w x) := by
    rw [transverse, transverse, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => pds_const_mul (l := [i.succ, i.succ]) _
  rw [e, ← mul_neg, final_guard.valid.poisson]
  simp_rw [h]
  rw [integral_mul_const, ← exposure]
  calc
    _ = (2*π)^3 * exposure * gain^2 *
        (radius w x ^ 2 * Real.exp (-radius w x) / base w) := by ring
    _ = _ := by rw [calibrated, one_mul]

/-! ## Formula of Mp3.1

Use squared radius as argument throughout: `mass q` is the manuscript
`m (√q)` and `kernel q` is its quotient by `q`, smoothly continued.
-/

def shellWeight (q : ℝ) := q ^ 2 / 2 * Real.exp (-q)
def mass (q : ℝ) := 1 - (1 + q + q ^ 2 / 2) * Real.exp (-q)
def kernel (q : ℝ) := ∫ t in (0:ℝ)..1, shellWeight (q*t)
def primitive (q : ℝ) := ∫ t in (0:ℝ)..q, kernel t

lemma mass_zero : mass 0 = 0 := by simp [mass]
lemma kernel_zero : kernel 0 = 0 := by simp [kernel, shellWeight]

lemma adjust {f : ℝ → ℝ} {a d d'} (h : HasDerivAt f d a) (e : d = d') : HasDerivAt f d' a :=
  e ▸ h

lemma mass_deriv (q) : HasDerivAt mass (shellWeight q) q := by
  have t := hasDerivAt_id' q
  have h := (((t.const_add 1).add ((t.pow 2).div_const 2)).mul t.neg.exp).const_sub 1
  refine adjust h ?_; dsimp [shellWeight]; ring

lemma cd_shell : ContDiff ℝ ∞ shellWeight := by unfold shellWeight; fun_prop
lemma cd_mass : ContDiff ℝ ∞ mass := by unfold mass; fun_prop

lemma cd_kernel : ContDiff ℝ ∞ kernel :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_const.integral contDiffAt_const
      (fun _ _ => (cd_shell.comp (contDiff_fst.mul contDiff_snd)).contDiffAt) (by simp)

lemma cd_primitive : ContDiff ℝ ∞ primitive :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_const.integral contDiffAt_id
      (fun _ _ => (cd_kernel.comp contDiff_snd).contDiffAt) (by simp)

lemma primitive_deriv (q) : HasDerivAt primitive (kernel q) q :=
  intervalIntegral.integral_hasDerivAt_right (cd_kernel.continuous.intervalIntegrable ..)
    (cd_kernel.continuous.stronglyMeasurableAtFilter ..) cd_kernel.continuous.continuousAt

lemma mass_eq (q) : mass q = q * kernel q := by
  rw [kernel, mul_comm, ← intervalIntegral.integral_mul_const]
  have d (t) : HasDerivAt (fun t => mass (q*t)) (shellWeight (q*t) * q) t :=
    adjust ((mass_deriv _).comp t ((hasDerivAt_id' t).const_mul q)) (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)]
  · rw [mul_one, mul_zero, mass_zero, sub_zero]
  · exact ((cd_shell.continuous.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable ..

lemma kernel_deriv (q) : HasDerivAt kernel (deriv kernel q) q :=
  (cd_kernel.differentiable (by decide) q).hasDerivAt

lemma shell_eq (q) : shellWeight q = kernel q + q * deriv kernel q := by
  have h := mass_deriv q
  rw [funext mass_eq] at h
  exact h.unique (adjust ((hasDerivAt_id' q).mul (kernel_deriv q)) (by rw [one_mul]))

lemma mass_mono : StrictMonoOn mass (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) cd_mass.continuous.continuousOn ?_
  rw [interior_Ici]
  intro q h
  have hq : 0 < q := h
  rw [(mass_deriv q).deriv, shellWeight]; positivity

variable {q : ℝ}

lemma mass_less (hq : 0 ≤ q) : mass q < 1 :=
  sub_lt_self _ (mul_pos (by positivity) (Real.exp_pos _))

lemma mass_pos (hq : 0 < q) : 0 < mass q :=
  mass_zero ▸ mass_mono self_mem_Ici (mem_Ici.mpr hq.le) hq

lemma kernel_pos (hq : 0 < q) : 0 < kernel q :=
  pos_of_mul_pos_right ((mass_eq q) ▸ mass_pos hq) hq.le

lemma kernel_nonneg (hq : 0 ≤ q) : 0 ≤ kernel q := by
  rcases hq.eq_or_lt with rfl|h
  · exact kernel_zero.ge
  · exact (kernel_pos h).le

lemma kernel_le (hq : 0 ≤ q) : kernel q ≤ 1 := by
  rcases hq.eq_or_lt with rfl|h
  · rw [kernel_zero]; norm_num
  rw [← mul_le_mul_iff_right₀ h, ← mass_eq, mul_one, mass]
  have t : 1 - q ≤ Real.exp (-q) := by rw [sub_eq_neg_add]; exact Real.add_one_le_exp _
  rw [sub_le_comm]
  exact t.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [sq_nonneg q]))

lemma weighted_kernel (hq : 0 ≤ q) : (1+q) * kernel q ≤ 10 := by
  rw [add_mul, one_mul, ← mass_eq]; linarith [kernel_le hq, mass_less hq]

lemma weighted_tail (hq : 0 ≤ q) : (1+q) * (1-mass q) ≤ 10 := by
  have t2 := Real.pow_div_factorial_le_exp q hq 2
  have t3 := Real.pow_div_factorial_le_exp q hq 3
  norm_num [Nat.factorial] at t2 t3
  rw [mass, sub_sub_cancel, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp q]

def potential (y : V 3) : ℝ :=
  -(Real.log (base (y 0)) + primitive (radius (y 0) (sp y))) / 2

lemma potential_tx (w x) :
    potential (tx w x) = -(Real.log (base w) + primitive (radius w x))/2 := rfl

lemma potential_zero : potential 0 = 0 := by simp [potential, base, primitive, radius]

lemma cd_base : ContDiff ℝ ∞ base := contDiff_const.add (contDiff_id.pow 2)

lemma cd_potential : ContDiff ℝ ∞ potential :=
  let b := cd_base.comp (contDiff_apply ℝ ℝ (0 : Fin 3))
  ((b.log (fun _ => (base_pos _).ne')).add (cd_primitive.comp
    ((cd_sq.comp contDiff_id.sp).div b (fun _ => (base_pos _).ne')))).neg.div_const 2

lemma by_curve {F : V 3 → ℝ} (hf : Differentiable ℝ F)
    (d : ℝ → V 2 → ℝ → V 2 → ℝ)
    (h : ∀ {w : ℝ → ℝ} {x : ℝ → V 2} {t v u}, HasDerivAt w v t → HasDerivAt x u t →
      HasDerivAt (fun t => F (tx (w t) (x t))) (d (w t) (x t) v u) t)
    (w x v u) :
    fderiv ℝ F (tx w x) (tx v u) = d w x v u := by
  have hw : HasDerivAt (fun t => w+t*v) v 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add w
  have hx : HasDerivAt (fun t => x+t • u) u (0:ℝ) := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  simpa using (((hf _).hasFDerivAt.comp_hasDerivAt 0 (hw.tx hx)).unique (h hw hx))

section

variable {w : ℝ → ℝ} {x : ℝ → V 2} {t v : ℝ} {u : V 2}

lemma dbase (hw : HasDerivAt w v t) :
    HasDerivAt (fun t => base (w t)) (2 * w t * v) t :=
  adjust ((hw.pow 2).const_add 1) (by norm_num)

def dRadius (w : ℝ) (x : V 2) (v : ℝ) (u : V 2) :=
  (2 * (x ⬝ᵥ u) - radius w x * (2*w*v)) / base w

lemma dradius (hw : HasDerivAt w v t) (hx : HasDerivAt x u t) :
    HasDerivAt (fun t => radius (w t) (x t)) (dRadius (w t) (x t) v u) t := by
  simp_rw [dRadius, radius, rad_sq]
  have hn := (base_pos (w t)).ne'
  refine adjust ((hx.dotProduct hx).div (dbase hw) hn) ?_
  rw [dotProduct_comm u]
  field_simp; ring

def grad (w : ℝ) (x : V 2) (v : ℝ) (u : V 2) :=
  -(w*v*(1-mass (radius w x)) + (x ⬝ᵥ u) * kernel (radius w x)) / base w

lemma dpotential (hw : HasDerivAt w v t) (hx : HasDerivAt x u t) :
    HasDerivAt (fun t => potential (tx (w t) (x t))) (grad (w t) (x t) v u) t := by
  refine adjust ((((dbase hw).log (base_pos _).ne').add
    ((primitive_deriv _).comp _ (dradius hw hx))).neg.div_const _) ?_
  rw [grad, dRadius, mass_eq]; ring

end

lemma potential_grad (w x v u) :
    fderiv ℝ potential (tx w x) (tx v u) = grad w x v u :=
  by_curve (cd_potential.differentiable (by decide)) grad dpotential w x v u

lemma pd_front (w x) :
    pd 0 potential (tx w x) = -(w * (1-mass (radius w x))) / base w := by
  rw [pd, ← tx_single_zero, potential_grad, grad]
  simp

lemma pd_side (i : Fin 2) (w x) :
    pd i.succ potential (tx w x) = -(x i * kernel (radius w x)) / base w := by
  rw [pd, ← tx_single_succ, potential_grad, grad]
  simp [dotProduct_single]

lemma cd_pd (i) : ContDiff ℝ ∞ (pd i potential) :=
  cd_potential.pd i (by decide)

def bendGrad (i : Fin 2) (w : ℝ) (x : V 2) (v : ℝ) (u : V 2) :=
  -(u i * kernel (radius w x) * base w +
    2 * x i * ((x ⬝ᵥ u) * deriv kernel (radius w x) - w * v * shellWeight (radius w x))) /
    base w ^ 2

lemma dcoord {x : ℝ → V 2} {t u} (hx : HasDerivAt x u t) (i) :
    HasDerivAt (fun t => x t i) (u i) t :=
  (ContinuousLinearMap.proj i : V 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

lemma bend_grad (i : Fin 2) (w x v u) :
    fderiv ℝ (pd i.succ potential) (tx w x) (tx v u) = bendGrad i w x v u := by
  refine by_curve ((cd_pd _).differentiable (by decide)) _ ?_ w x v u
  intro a b t c d ha hb
  simp_rw [pd_side]
  have hn := (base_pos (a t)).ne'
  refine adjust (((dcoord hb i).mul ((kernel_deriv _).comp _ (dradius ha hb))).neg.div
    (dbase ha) hn) ?_
  dsimp
  rw [bendGrad, dRadius, shell_eq]
  field_simp
  ring

lemma second_side (i : Fin 2) (w x) :
    pd i.succ (pd i.succ potential) (tx w x) =
      -(kernel (radius w x) * base w + 2 * x i ^ 2 * deriv kernel (radius w x)) /
        base w ^ 2 := by
  rw [pd, ← tx_single_succ, bend_grad, bendGrad, dotProduct_single, Pi.single_eq_same]
  ring

lemma potential_poisson (w x) :
    -transverse potential (tx w x) =
      radius w x ^ 2 * Real.exp (-radius w x) / base w := by
  rw [transverse, Fin.sum_univ_two, second_side, second_side]
  have hn := (base_pos w).ne'
  have e : (x 0)^2 + (x 1)^2 = radius w x * base w := by
    rw [radius, div_mul_cancel₀ _ hn, rad_sq]
    simp [dotProduct, sq]
  calc
    _ = (2 * kernel (radius w x) * base w + 2 * ((x 0)^2 + (x 1)^2) *
        deriv kernel (radius w x)) / base w ^ 2 := by ring
    _ = 2 * shellWeight (radius w x) / base w := by
      rw [e, shell_eq]; field_simp
    _ = _ := by rw [shellWeight]; ring

lemma radius_nonneg (w x) : 0 ≤ radius w x := div_nonneg (sq_nonneg _) (base_pos w).le

lemma weighted_pd (w x) (i) :
    |pd i potential (tx w x)| * (1 + rad (tx w x) ^ 2) ≤ rad (tx w x) * 10 := by
  have hn := base_pos w
  have hq := radius_nonneg w x
  have hc : |tx w x i| ≤ rad (tx w x) := by
    exact (norm_le_pi_norm _ i).trans (norm_le_rad _)
  have e : 1 + rad (tx w x)^2 = base w * (1 + radius w x) := by
    rw [radius, mul_add, mul_one, mul_div_cancel₀ _ hn.ne', rad_sq, Pulse.tx_dot, rad_sq, base]; ring
  suffices ∃ a : ℝ, 0 ≤ a ∧ (1 + radius w x)*a ≤ 10 ∧
      pd i potential (tx w x) = -(tx w x i * a) / base w by
    obtain ⟨a, ha, b, p⟩ := this
    rw [p, e, abs_div, abs_neg, abs_mul, abs_of_nonneg ha, abs_of_pos hn,
      ← mul_assoc, div_mul_cancel₀ _ hn.ne', mul_assoc, mul_comm a]
    exact mul_le_mul hc b (by positivity) (rad_nonneg _)
  cases i using Fin.cases with
  | zero => exact ⟨_, sub_nonneg.mpr (mass_less hq).le, weighted_tail hq, pd_front ..⟩
  | succ i => exact ⟨_, kernel_nonneg hq, weighted_kernel hq, pd_side ..⟩

lemma decay_pd (i) : Tendsto (pd i potential) (cocompact _) (𝓝 0) := by
  have h : Tendsto (fun y : V 3 => rad y) (cocompact _) atTop := rad_escape.mp tendsto_id
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (10:ℝ))).div_atTop h)
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with y hy
  rw [Real.norm_eq_abs, le_div_iff₀ hy]
  have hb := weighted_pd (y 0) (sp y) i
  rw [tx_sp] at hb
  refine le_of_mul_le_mul_left (le_trans ?_ hb) hy
  rw [mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

lemma potential_decay : Tendsto (fderiv ℝ potential) (cocompact _) (𝓝 0) := by
  refine tends_form fun v => ?_
  have e : v = ∑ i, v i • Pi.single i (1:ℝ) := by funext; simp [Pi.single_apply]
  rw [e]
  simp_rw [map_sum, map_smul]
  simpa only [pd, smul_zero, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => (decay_pd i).const_smul (v i)))

theorem identified : potential = target := by
  refine poisson_unique (cd_potential.of_le (by decide)) (cd_target.of_le (by decide))
    (potential_zero.trans target_zero.symm) potential_decay target_decay fun y => ?_
  rw [← tx_sp y, ← neg_inj, potential_poisson, target_poisson]

/-! ## Bend on the negative horizontal ray

Bend is the first transverse partial. On this ray (`w=0`, `x=(-r, 0)`)
it is the manuscript's scalar bend magnitude. Its derivative is
`rise (r^2)`; multiply by `r^2` to see the clean change-of-sign argument.
-/

def left (r : ℝ) : V 2 := ![-r, 0]
def point (r) := tx 0 (left r)
def bend := pd (Fin.succ (0:Fin 2)) potential

def crest (r : ℝ) := r * kernel (r^2)
def rise (q : ℝ) := 2 * shellWeight q - kernel q
def test (q : ℝ) := q * rise q

lemma left_zero (r) : left r 0 = -r := rfl
lemma left_one (r) : left r 1 = 0 := rfl
lemma base_zero : base 0 = 1 := by simp [base]

lemma radius_left (r) : radius 0 (left r) = r ^ 2 := by
  simp [radius, base_zero, rad_sq, dotProduct, left_zero, left_one, ← sq]

lemma bend_point (r) : bend (point r) = crest r := by
  rw [bend, point, pd_side, radius_left, base_zero, left_zero, crest]; ring

lemma crest_zero : crest 0 = 0 := zero_mul _
lemma crest_pos {r} (hr : 0 < r) : 0 < crest r := mul_pos hr (kernel_pos (by positivity))
lemma crest_deriv (r) : HasDerivAt crest (rise (r^2)) r :=
  adjust ((hasDerivAt_id' r).mul
    ((kernel_deriv _).comp _ ((hasDerivAt_id' r).pow 2))) (by
      rw [rise, shell_eq]; dsimp; ring)

lemma crest_continuous : Continuous crest :=
  continuous_iff_continuousAt.mpr fun r => (crest_deriv r).continuousAt

lemma rise_deriv (q) : HasDerivAt rise (deriv rise q) q :=
  ((((cd_shell.differentiable (by decide) q).const_mul 2).sub
    (kernel_deriv q).differentiableAt)).hasDerivAt

lemma test_zero : test 0 = 0 := zero_mul _

lemma test_eq (q) : test q = q^3 * Real.exp (-q) - mass q := by
  rw [test, rise, shellWeight, mass_eq]; ring

lemma test_deriv (q) : HasDerivAt test ((5-2*q)*shellWeight q) q := by
  have d := hasDerivAt_id' q
  rw [funext test_eq]
  exact adjust (((d.pow 3).mul d.neg.exp).sub (mass_deriv q)) (by dsimp [shellWeight]; ring)

lemma test_continuous : Continuous test :=
  continuous_iff_continuousAt.mpr fun q => (test_deriv q).continuousAt

lemma shell_pos (hq : 0 < q) : 0 < shellWeight q := by unfold shellWeight; positivity

lemma test_up : StrictMonoOn test (Icc 0 (5/2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) test_continuous.continuousOn ?_
  rw [interior_Icc]
  rintro q ⟨a, b⟩
  rw [(test_deriv q).deriv]
  exact mul_pos (by linarith) (shell_pos a)

lemma test_down : StrictAntiOn test (Ici (5/2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici ..) test_continuous.continuousOn ?_
  rw [interior_Ici]
  intro q h
  change 5/2 < q at h
  rw [(test_deriv q).deriv]
  exact mul_neg_of_neg_of_pos (by linarith) (shell_pos (by linarith))

lemma test_early (hq : 0 < q) (h : q ≤ 5/2) : 0 < test q := by
  rw [← test_zero]
  exact test_up ⟨le_rfl, hq.le.trans h⟩ ⟨hq.le, h⟩ hq

lemma peak_exists : ∃ r : ℝ, 0 < r ∧ 5/2 < r^2 ∧ test (r^2) = 0 := by
  have hn : test 20 < 0 := by
    have h := Real.pow_div_factorial_le_exp 20 (by norm_num) 6
    norm_num [Nat.factorial] at h
    rw [test_eq, mass, sub_neg, lt_sub_iff_add_lt, ← add_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    exact lt_of_lt_of_le (by norm_num) h
  obtain ⟨q, h, e⟩ := intermediate_value_Ioo' (by norm_num : (5:ℝ)/2 ≤ 20)
    test_continuous.continuousOn ⟨hn, test_early (by norm_num) le_rfl⟩
  have hq := lt_trans (by norm_num : (0:ℝ) < 5/2) h.1
  exact ⟨√q, by positivity, by rw [Real.sq_sqrt hq.le]; exact h.1, by rwa [Real.sq_sqrt hq.le]⟩

def peak : ℝ := peak_exists.choose

lemma pk_pos : 0 < peak := peak_exists.choose_spec.1
lemma pk_sq : 0 < peak ^ 2 := pow_pos pk_pos _
lemma pk_high : 5/2 < peak ^ 2 := peak_exists.choose_spec.2.1
lemma pk_test : test (peak^2) = 0 := peak_exists.choose_spec.2.2
lemma pk_rise : rise (peak^2) = 0 := (mul_eq_zero.mp pk_test).resolve_left pk_sq.ne'

lemma rise_before {r} (hr : 0 < r) (hr' : r < peak) : 0 < rise (r^2) := by
  have hp := pow_pos hr 2
  suffices 0 < test (r^2) from pos_of_mul_pos_right this hp.le
  rcases le_total (r^2) (5/2) with h | h
  · exact test_early hp h
  · rw [← pk_test]
    exact test_down h pk_high.le (pow_lt_pow_left₀ hr' hr.le (by decide))

lemma above_deriv : deriv rise (peak^2) < 0 := by
  have e := (test_deriv (peak^2)).unique ((hasDerivAt_id' _).mul (rise_deriv _))
  rw [pk_rise, mul_zero, zero_add] at e
  by_contra! h
  have t := mul_nonneg pk_sq.le h
  rw [← e] at t
  exact (mul_neg_of_neg_of_pos (by linarith [pk_high]) (shell_pos pk_sq)).not_ge t

lemma crest_up : StrictMonoOn crest (Icc 0 peak) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) crest_continuous.continuousOn ?_
  rw [interior_Icc]
  intro r h
  rw [(crest_deriv r).deriv]
  exact rise_before h.1 h.2

lemma crest_down : StrictAntiOn crest (Ici peak) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) crest_continuous.continuousOn ?_
  rw [interior_Ici]
  intro r h
  have e := pow_lt_pow_left₀ (show peak < r from h) pk_pos.le (by decide : 2 ≠ 0)
  have hn := test_down pk_high.le (pk_high.trans e).le e
  rw [pk_test, test] at hn
  rw [(crest_deriv r).deriv]
  by_contra! t; exact hn.not_ge (mul_nonneg (sq_nonneg _) t)

def height := crest peak
lemma height_pos : 0 < height := crest_pos pk_pos

lemma crest_strict {r} (hr : 0 ≤ r) (hn : r ≠ peak) : crest r < height := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact crest_up ⟨hr, h.le⟩ ⟨pk_pos.le, le_rfl⟩ h
  · exact crest_down self_mem_Ici h.le h

lemma crest_le {r} (hr : 0 ≤ r) : crest r ≤ height := by
  rcases eq_or_ne r peak with rfl|hne
  · exact le_rfl
  exact (crest_strict hr hne).le

lemma half_exists : ∃ r ∈ Ioo 0 peak, crest r = height / 2 :=
  intermediate_value_Ioo pk_pos.le crest_continuous.continuousOn
    ⟨by rw [crest_zero]; exact half_pos height_pos, half_lt_self height_pos⟩

def low : ℝ := half_exists.choose
lemma low_pos : 0 < low := half_exists.choose_spec.1.1
lemma low_lt : low < peak := half_exists.choose_spec.1.2
lemma low_crest : crest low = height / 2 := half_exists.choose_spec.2
lemma low_rise : 0 < rise (low^2) := rise_before low_pos low_lt

lemma low_le {r} (hr : 0 ≤ r) (h : height / 2 ≤ crest r) : low ≤ r := by
  by_contra! hn
  rw [← low_crest] at h
  exact (crest_up ⟨hr, (hn.trans low_lt).le⟩ ⟨low_pos.le, low_lt.le⟩ hn).not_ge h

lemma between {t r} (h₁ : low < t) (h₂ : t < r) (h : height / 2 ≤ crest r) :
    height / 2 < crest t := by
  rcases le_total t peak with a | a
  · rw [← low_crest]
    exact crest_up ⟨low_pos.le, low_lt.le⟩ ⟨(low_pos.trans h₁).le, a⟩ h₁
  · exact h.trans_lt (crest_down a (a.trans h₂.le) h₂)

/-! ## Comparing with the ray -/

lemma left_bound (x : V 2) : -x 0 ≤ rad x :=
  (neg_le_abs _).trans ((norm_le_pi_norm _ _).trans (norm_le_rad _))

lemma left_eq {x : V 2} (e : -x 0 = rad x) : left (rad x) = x := by
  have h := rad_sq x
  rw [← e, neg_sq, dotProduct, Fin.sum_univ_two, ← sq, ← sq] at h
  have hz : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  rw [← e]
  funext i; fin_cases i
  · exact neg_neg _
  · exact hz.symm

lemma compare (w) {x} (hr : 0 < rad x) :
    bend (tx w x) ≤ crest (rad x) ∧
      (bend (tx w x) = crest (rad x) → tx w x = point (rad x)) := by
  have hb := base_pos w
  have hq : 0 < radius w x := div_pos (by positivity) hb
  have e1 : bend (tx w x) = (-x 0) * kernel (radius w x) / base w := by
    rw [bend, pd_side, neg_mul]

  rcases eq_or_ne w 0 with rfl|hw
  · rw [e1, base_zero, div_one, radius, base_zero, div_one, crest]
    have hk := kernel_pos (pow_pos hr 2)
    refine ⟨mul_le_mul_of_nonneg_right (left_bound x) hk.le, fun h => ?_⟩
    rw [point, left_eq (mul_right_cancel₀ hk.ne' h)]
  · suffices bend (tx w x) < crest (rad x) from
      ⟨this.le, fun h => (this.ne h).elim⟩
    have hs : radius w x < rad x ^ 2 := div_lt_self (by positivity)
      (lt_add_of_pos_right _ (sq_pos_of_ne_zero hw))
    rw [← mul_lt_mul_iff_right₀ hr, e1]
    calc
      _ ≤ rad x * (rad x * kernel (radius w x) / base w) := by
        have := kernel_pos hq
        gcongr
        exact left_bound _
      _ = mass (radius w x) := by rw [mass_eq, radius]; ring
      _ < mass (rad x ^ 2) := mass_mono hq.le (sq_nonneg (rad x)) hs
      _ = _ := by rw [mass_eq, crest]; ring

lemma bend_pos_rad {w x} (h : 0 < bend (tx w x)) : 0 < rad x := by
  rcases (rad_nonneg x).eq_or_lt with he|hp
  · rw [bend, pd_side, rad_eq_zero.mp he.symm] at h
    simp at h
  · exact hp

lemma bend_peak : bend (point peak) = height := bend_point _

lemma bend_strict (y) (h : y ≠ point peak) : bend y < height := by
  rw [← tx_sp y] at h ⊢
  by_contra! hn
  have hr := bend_pos_rad (height_pos.trans_le hn)
  obtain ⟨a, b⟩ := compare (y 0) hr
  rcases eq_or_ne (rad (sp y)) peak with e|e
  · apply h
    exact (b (a.antisymm ((crest_le hr.le).trans hn))).trans (congrArg _ e)
  · exact (crest_strict hr.le e).not_ge (hn.trans a)

lemma center (x) : pd 0 potential (tx 0 x) = 0 := by rw [pd_front]; simp

lemma sign_tx {w} (hw : w ≠ 0) (x) : w * pd 0 potential (tx w x) < 0 := by
  rw [pd_front, ← mul_div_assoc, mul_neg, ← mul_assoc, ← sq]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero hw)
    (sub_pos.mpr (mass_less (radius_nonneg ..))))) (base_pos _)

/-! Nd2 biased model. We can compare values even more directly:
a transverse stationary point gives `crest r ≥ height / 2` by
`compare`. Along this interval of radii the value on the negative
horizontal ray is decreasing, and by `pd_front` and radial symmetry
the biased value at any other point of radius r is strictly lower. -/

def bias := ordinary potential height

lemma cd_bias : ContDiff ℝ ∞ bias :=
  (contDiff_const.mul cd_potential).sub (contDiff_apply ..)

lemma axial_max (w x) : potential (tx w x) ≤ potential (tx 0 x) := by
  rcases eq_or_ne w 0 with rfl|hw
  · exact le_rfl
  let f (t : ℝ) := potential (tx (t*w) x)
  have d t : HasDerivAt f (grad (t*w) x w 0) t :=
    dpotential (adjust ((hasDerivAt_id' t).mul_const w) (one_mul w)) (hasDerivAt_const _ _)
  have h : StrictAntiOn f (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (d t).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro t ht
    rw [(d t).deriv, grad, dotProduct_zero, zero_mul, add_zero, mul_assoc t, ← sq]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos ht (sq_pos_of_ne_zero hw))
      (sub_pos.mpr (mass_less (radius_nonneg ..))))) (base_pos _)
  simpa [f] using (h self_mem_Ici (mem_Ici.mpr zero_le_one) zero_lt_one).le

lemma comparison_bias (w x) : bias (tx w x) ≤ bias (point (rad x)) := by
  have e : potential (tx 0 x) = potential (point (rad x)) := by
    rw [point, potential_tx, potential_tx, radius_left, radius, base_zero, div_one]
  refine sub_le_sub (mul_le_mul_of_nonneg_left ((axial_max w x).trans_eq e)
    (div_pos (by norm_num) height_pos).le) ?_
  exact neg_le.mp (left_bound x)

lemma fderiv_bias (y) : fderiv ℝ bias y =
    (2/height) • fderiv ℝ potential y - (ContinuousLinearMap.proj 1) :=
  (((cd_potential.differentiable (by decide) y).hasFDerivAt.const_smul (2/height)).sub
    (ContinuousLinearMap.proj 1).hasFDerivAt).fderiv

def east : V 3 := Pi.single 1 1

lemma east_bias (y) : fderiv ℝ bias y east = 2/height * bend y - 1 := by
  rw [fderiv_bias]
  change 2/height * bend y - east 1 = _
  rw [east, Pi.single_eq_same]

lemma dpoint (r) : HasDerivAt point (-east) r := by
  have e : point = fun r => r • -east := by
    funext r i
    fin_cases i <;> simp [point, left, east] <;> rfl
  rw [e]
  simpa only [one_smul] using (hasDerivAt_id' r).smul_const (-east)

lemma drops {r} (h : height/2 ≤ crest r) :
    StrictAntiOn (bias ∘ point) (Icc low r) := by
  have d t := (cd_bias.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t (dpoint t)
  refine strictAntiOn_of_deriv_neg (convex_Icc ..)
    (fun t _ => (d t).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro t ht
  rw [(d t).deriv, map_neg, east_bias, bend_point, neg_neg_iff_pos, sub_pos, div_mul_eq_mul_div,
    lt_div_iff₀ height_pos]
  linarith [between ht.1 ht.2 h]

lemma best (y) (hn : y ≠ point low)
    (hy : ∀ x, fderiv ℝ bias y (tx 0 x) = 0) : bias y < bias (point low) := by
  suffices ∀ w x, tx w x ≠ point low → bend (tx w x) = height/2 →
      bias (tx w x) < bias (point low) by
    have h : fderiv ℝ bias y east = 0 := by
      change fderiv ℝ bias y (Pi.single (Fin.succ 0) 1) = _
      rw [← tx_single_succ, hy]
    rw [east_bias, sub_eq_zero, div_mul_eq_mul_div, div_eq_one_iff_eq height_pos.ne'] at h
    rw [← tx_sp y] at hn h ⊢
    exact this _ _ hn (by linarith)
  intro w x hn h
  have hr := bend_pos_rad ((half_pos height_pos).trans_eq h.symm)
  obtain ⟨a, b⟩ := compare w hr
  have he := h.symm.trans_le a
  rcases (low_le hr.le he).eq_or_lt with e | e
  · rw [← e] at b
    exact (hn (b (h.trans low_crest.symm))).elim
  · exact (comparison_bias ..).trans_lt (drops he (left_mem_Icc.mpr e.le)
      (right_mem_Icc.mpr e.le) e)

lemma potential_left (r v) :
    fderiv ℝ potential (point r) v = crest r * v 1 := by
  rw [← tx_sp v, point, potential_grad, grad, radius_left, base_zero, crest]
  simp [dotProduct, left]
  exact mul_right_comm ..

lemma bias_critical : fderiv ℝ bias (point low) = 0 := by
  ext v
  rw [fderiv_bias]
  change 2 / height * fderiv ℝ potential (point low) v - v 1 = 0
  rw [potential_left, low_crest]
  have := height_pos
  field_simp; ring

/-! ## Nondegeneracy

Off the distinguished horizontal component, the partials each have
a matching coordinate factor. This reduces Hessian definiteness to signs
and one-dimensional differentiation on the ray.
-/

def Inward (F : V 3 → ℝ) (z : V 3) (i : Fin 3) :=
  ∃ g : V 3 → ℝ, ContDiff ℝ ∞ g ∧
    (∀ y, pd i F y = g y * y i) ∧ g z < 0

section

variable {F : V 3 → ℝ} {z : V 3}

lemma Inward.entries {i} (h : Inward F z i) (hz : z i = 0) :
    pd i (pd i F) z < 0 ∧ ∀ j, j ≠ i → pd j (pd i F) z = 0 := by
  obtain ⟨g, hg, e, hneg⟩ := h
  have t (j) : pd j (pd i F) z = g z * (Pi.single j 1 : V 3) i := by
    let p : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    rw [funext e, pd]
    change fderiv ℝ (g * ⇑p) z _ = _
    rw [((hg.differentiable (by decide) z).hasFDerivAt.mul p.hasFDerivAt).fderiv]
    simp [p, hz]
  exact ⟨by simpa [t], fun j h => by simp [t, h.symm]⟩

lemma negative_hessian (hf : ContDiff ℝ ∞ F) {r : ℝ}
    (h₀ : Inward F (point r) 0)
    (h₂ : Inward F (point r) 2)
    {c} (hd : HasDerivAt (pd 1 F ∘ point) c r) (hc : 0 < c)
    (v : V 3) (hv : v ≠ 0) :
    d2 F (point r) v v < 0 := by
  have h₁ : pd 1 (pd 1 F) (point r) < 0 := by
    have t := (((hf.pd 1 (m := ∞) (by decide)).differentiable
      (by decide) _).hasFDerivAt.comp_hasDerivAt r (dpoint r)).unique hd
    rw [map_neg] at t
    exact neg_pos.mp (t.symm ▸ hc)
  let H := d2 F (point r)
  let b (i) : V 3 := Pi.single i 1
  have symm : ∀ u v, H u v = H v u := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have ent i j : H (b i) (b j) = pd i (pd j F) (point r) :=
    (pd_pd_eq (hf.contDiffAt.of_le (by decide)) _ _).symm
  obtain ⟨a₀, o₀⟩ := h₀.entries rfl
  obtain ⟨a₂, o₂⟩ := h₂.entries rfl
  have diag i : H (b i) (b i) < 0 := by rw [ent]; fin_cases i <;> assumption
  have off i j (hne : i ≠ j) : H (b i) (b j) = 0 := by
    have endpt k l (ne : k ≠ l) (h : l ≠ 1) : H (b k) (b l) = 0 := by
      rw [ent]
      fin_cases l
      · exact o₀ _ ne
      · exact (h rfl).elim
      · exact o₂ _ ne
    rcases eq_or_ne j 1 with rfl|h
    · rw [symm]; exact endpt _ _ hne.symm hne
    · exact endpt _ _ hne h
  have e : v = ∑ i, v i • b i := by funext; simp [b, Pi.single_apply]

  have row i : H (b i) v = v i * H (b i) (b i) := by
    conv => lhs; rw [e, map_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => by
      rw [map_smul, off _ _ hj.symm, smul_zero]), map_smul]
    rfl
  have row' i : H v (v i • b i) = v i ^ 2 * H (b i) (b i) := by
    rw [map_smul, symm, row, smul_eq_mul, sq, mul_assoc]
  change H v v < 0
  rw [show H v v = H v _ from congrArg (H v) e, map_sum]
  simp_rw [row']
  apply Finset.sum_neg'
  · exact fun i _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (diag i).le
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra! h; exact hv (funext h)
    exact ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (diag i)⟩

end

def radial (y : V 3) := radius (y 0) (sp y)
def den (y : V 3) := base (y 0)

lemma den_ne (y) : den y ≠ 0 := (base_pos _).ne'

lemma radial_point (r) : radial (point r) = r ^ 2 := radius_left r
lemma den_point (r) : den (point r) = 1 := base_zero

lemma cd_den : ContDiff ℝ ∞ den :=
  cd_base.comp (contDiff_apply ..)

lemma cd_radial : ContDiff ℝ ∞ radial :=
  (cd_sq.comp contDiff_id.sp).div cd_den den_ne

lemma front_in (r) : Inward potential (point r) 0 := by
  refine ⟨fun y => -(1-mass (radial y)) / den y,
    (contDiff_const.sub (cd_mass.comp cd_radial)).neg.div
      cd_den den_ne, ?_, ?_⟩
  · intro y; dsimp only
    conv => lhs; rw [← tx_sp y, pd_front]
    rw [radial, den]; ring
  · dsimp only; rw [radial_point, den_point, div_one]
    exact neg_neg_of_pos (sub_pos.mpr (mass_less (sq_nonneg _)))

lemma side_in {r} (hr : 0 < r) : Inward potential (point r) 2 := by
  refine ⟨fun y => -kernel (radial y) / den y,
    (cd_kernel.comp cd_radial).neg.div cd_den den_ne, ?_, ?_⟩
  · intro y; dsimp only
    conv => lhs; rw [← tx_sp y]; rw [show (2:Fin 3) = (1:Fin 2).succ from rfl, pd_side]
    rw [radial, den, show sp y 1 = y 2 from rfl]; ring
  · dsimp only; rw [radial_point, den_point, div_one]
    exact neg_neg_of_pos (kernel_pos (pow_pos hr 2))

lemma bias_negative (v) (hv : v ≠ 0) : d2 bias (point low) v v < 0 := by
  have h : HasDerivAt (pd 1 potential ∘ point) (rise (low^2)) low := by
    rw [show pd 1 potential ∘ point = crest from funext bend_point]; exact crest_deriv _
  have t := negative_hessian cd_potential (front_in low) (side_in low_pos) h low_rise v hv
  rw [d2, funext fderiv_bias, fderiv_sub_const]
  change (fderiv ℝ ((2/height) • fderiv ℝ potential) (point low)) v v < 0
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ potential) (2/height)]
  exact mul_neg_of_pos_of_neg (div_pos (by norm_num) height_pos) t

lemma bend_in_front : Inward bend (point peak) 0 := by
  refine ⟨fun y => 2 * y 1 * shellWeight (radial y) / den y ^ 2,
    ((contDiff_const.mul (contDiff_apply ..)).mul (cd_shell.comp cd_radial)).div
      (cd_den.pow 2) (fun y => pow_ne_zero _ (den_ne y)), ?_, ?_⟩
  · intro y; dsimp only
    rw [pd, ← tx_single_zero, bend]
    conv => lhs; rw [← tx_sp y, bend_grad, bendGrad]
    rw [radial, den, Pi.zero_apply, dotProduct_zero, show sp y 0 = y 1 from rfl]
    ring
  · dsimp only; rw [radial_point, den_point, one_pow, div_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos pk_pos))
      (shell_pos pk_sq)

lemma bend_in_side : Inward bend (point peak) 2 := by
  have hk := (contDiff_infty_iff_deriv.mp cd_kernel).2
  refine ⟨fun y => -2 * y 1 * deriv kernel (radial y) / den y ^ 2,
    ((contDiff_const.mul (contDiff_apply ..)).mul (hk.comp cd_radial)).div
      (cd_den.pow 2) (fun y => pow_ne_zero _ (den_ne y)), ?_, ?_⟩
  · intro y; dsimp only
    rw [show (2:Fin 3) = (1:Fin 2).succ from rfl, pd, ← tx_single_succ, bend]
    conv => lhs; rw [← tx_sp y, bend_grad, bendGrad]
    rw [radial, den, dotProduct_single, Pi.single_eq_of_ne (by decide),
      show sp y 0 = y 1 from rfl, show sp y 1 = y 2 from rfl]
    change _ = _ * y 2
    ring
  · dsimp only; rw [radial_point, den_point, one_pow, div_one]
    have t := pk_rise
    rw [rise, shell_eq] at t
    refine mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by norm_num) (neg_neg_of_pos pk_pos)) ?_
    by_contra! hn
    linarith [kernel_pos pk_sq, mul_nonneg pk_sq.le hn]

lemma pd_bend_point (r) : pd 1 bend (point r) = -rise (r^2) := by
  change pd (Fin.succ 0) (pd (Fin.succ 0) potential) (tx _ _) = _
  rw [second_side, radius_left, base_zero, left_zero, rise, shell_eq]; ring

lemma bend_negative (v) (hv : v ≠ 0) : d2 bend (point peak) v v < 0 := by
  have h : HasDerivAt (pd 1 bend ∘ point) (-(deriv rise (peak^2)*(2*peak))) peak := by
    rw [show pd 1 bend ∘ point = _ from funext pd_bend_point]
    exact adjust ((rise_deriv _).comp _ ((hasDerivAt_id' peak).pow 2)).neg (by norm_num)
  exact negative_hessian (cd_pd (Fin.succ 0)) bend_in_front bend_in_side h
    (neg_pos.mpr (mul_neg_of_neg_of_pos above_deriv (mul_pos (by norm_num) pk_pos))) v hv

lemma bend_critical : fderiv ℝ bend (point peak) = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards with y
  rcases eq_or_ne y (point peak) with rfl|h
  · exact le_rfl
  · exact (bend_strict y h).le.trans_eq bend_peak.symm

def ideal : Ideal where
  F := potential
  μ := height
  best := left low
  fold := left peak
  cd := cd_potential
  zero := potential_zero
  center := center
  sign y h := by
    conv => lhs; rhs; rw [← tx_sp y]
    exact sign_tx h _
  bend_peak := bend_peak
  μ_pos := height_pos
  bend_strict := bend_strict
  bend_critical := bend_critical
  bend_hess := bend_negative
  fold_perp := by
    rw [show (2:Fin 3) = (1:Fin 2).succ from rfl, pd_side, left_one]
    simp
  fold_hess := ((side_in pk_pos).entries rfl).1
  best_strict := best
  best_critical := bias_critical
  best_hess := bias_negative

end LongShot

public theorem longDesign : LongDesign :=
  ⟨LongShot.realize LongShot.ideal LongShot.identified⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Profile.Lab.longDesign

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
