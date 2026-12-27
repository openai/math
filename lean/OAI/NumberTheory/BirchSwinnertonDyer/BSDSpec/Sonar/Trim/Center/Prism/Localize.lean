module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Seam
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Laplace
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Shape
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Chant
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Rate

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Prism

open Set Filter Choir
open scoped Topology ContDiff

section


open Recovery Fan MeasureTheory

variable {R : ℝ} (hw : Wide R)

/-! ## Scale manipulations -/

def pitch (R : ℝ) : Pitch := ⟨100*(R*L R), 1⟩

def scale (R : ℝ) := 25*R/4

theorem pitch_h : (pitch R).h = scale R * L R := by
  simp only [Pitch.h, pitch, scale]; ring

def k (R : ℝ) := ⌊R*L R/100⌋₊

theorem pitch_k : (pitch R).k = k R := by
  simp only [Pitch.k, Pitch.D, pitch, k]; congr 1; ring

include hw

theorem R_large : 10^6 ≤ R := by
  refine le_trans ?_ hw
  rw [show (100:ℝ) = 50+50 by norm_num, Real.exp_add, ← pow_two]
  grw [← Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 50)]
  norm_num

theorem size : 10^6 ≤ R*L R :=
  (R_large hw).trans (le_mul_of_one_le_right hw.Rpos.le hw.one_le_L)

theorem valid : (pitch R).Valid := by
  constructor <;> simp only [pitch, Pitch.D] <;> linarith [size hw]

theorem scale_pos : 0 < scale R := by unfold scale; have := hw.Rpos; positivity

theorem k_upper : k R ≤ R*L R/100 :=
  Nat.floor_le (by linarith [size hw])

theorem k_large : 30 ≤ k R :=
  Nat.le_floor (by push_cast; linarith [size hw])

/-! ## Cutoff -/

def profile := profile_nonempty.some

def veil (R t : ℝ) : ℂ := V profile (pitch R) (scale R * t)

theorem veil_smooth : ContDiff ℝ ∞ (veil R) :=
  Complex.ofRealCLM.contDiff.comp ((V_smooth _ (valid hw)).comp
    (contDiff_const.mul contDiff_id))

theorem veil_bound (t : ℝ) : ‖veil R t‖ ≤ 1 := by
  have e := V_mem profile (valid hw) (t := scale R * t)
  rw [veil, Complex.norm_real, Real.norm_of_nonneg e.1]
  exact e.2

theorem veil_zero {t : ℝ} (ht : L R < |t|) : veil R t = 0 := by
  rw [veil, V_zero _ (valid hw), Complex.ofReal_zero]
  rw [pitch_h, abs_mul, abs_of_pos (scale_pos hw)]
  exact mul_lt_mul_of_pos_left ht (scale_pos hw)

theorem veil_one {t : ℝ} (ht : |t| ≤ L R/4) : veil R t = 1 := by
  rw [veil, V_one _ (valid hw), Complex.ofReal_one]
  rw [pitch_h, abs_mul, abs_of_pos (scale_pos hw), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht (scale_pos hw).le

theorem veil_cpt : HasCompactSupport (veil R) :=
  .of_support_subset_isCompact isCompact_Icc (fun _ h =>
    abs_le.mp (le_of_not_gt (fun h' => h (veil_zero hw h'))))

/-! ## Time-side pulse -/

def pulse (R t : ℝ) := veil R t * Box.tone R t

theorem pulse_smooth : ContDiff ℝ ∞ (pulse R) :=
  (veil_smooth hw).mul (Box.tone_click hw.Rpos).enhance.choose_spec.smooth

theorem pulse_le (t : ℝ) : ‖pulse R t‖ ≤ ‖Box.tone R t‖ := by
  rw [pulse, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (veil_bound hw t)

theorem pulse_cpt : HasCompactSupport (pulse R) :=
  (veil_cpt hw).mul_right

theorem pulse_integrable : Integrable (pulse R) :=
  (pulse_smooth hw).continuous.integrable_of_hasCompactSupport (pulse_cpt hw)

theorem pulse_integral : ∫ t, ‖pulse R t‖ ≤ 10^5 / R :=
  (integral_mono (pulse_integrable hw).norm (Box.tone_click hw.Rpos).integrable.norm
    (pulse_le hw)).trans (Box.tone_click hw.Rpos).integral

omit hw in
theorem tone_norm (t : ℝ) : ‖Box.tone R t‖ = Moment.phi (R*t) := by
  rw [Box.tone, Moment.phi, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    (by decide : Even 24).pow_abs]

theorem shape : Shape R (pulse R) := by
  refine ⟨fun t ht => by rw [pulse, veil_zero hw ht, zero_mul], ?_⟩
  have bound (t : ℝ) : ‖pulse R t‖ ≤ 1 * Moment.phi (R*t) := by
    rw [one_mul, ← tone_norm]; exact pulse_le hw t
  refine ⟨zero_le_one, zero_le_one, zero_le_one, bound, fun t ht => ?_, fun t _ => bound t⟩
  have big : 4 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by linarith [R_large hw])
  have tiny : 1 / Real.sqrt R ≤ L R / 4 := by
    exact div_le_div₀ hw.Lpos.le hw.one_le_L (by norm_num) big
  rw [pulse, veil_one hw (ht.trans tiny), one_mul, one_mul, tone_norm]

/-! ## Bounds on F and its derivative -/

def F (R : ℝ) := lap (pulse R)

theorem F_diff : Differentiable ℂ (F R) :=
  Box.diff_forth (pulse_smooth hw).continuous (pulse_cpt hw)

theorem F_iter (j : ℕ) (z : ℂ) :
    ‖iteratedDeriv j (F R) z‖ ≤ L R ^ j * Real.exp (L R * |z.re|) * (10^5/R) := by
  have hf : BSD.P1.LaplaceAt (pulse R) z :=
    .of_forall (forth_int (pulse_smooth hw).continuous (pulse_cpt hw))
  change ‖iteratedDeriv j (BSD.P1.laplace _) z‖ ≤ _
  rw [hf.iterated_eq]
  refine (norm_integral_le_of_norm_le ((pulse_integrable hw).norm.const_mul
    (L R ^ j * Real.exp (L R * |z.re|))) ?_).trans ?_
  · refine .of_forall (fun t => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt |t| (L R) with small | big
    · grw [Blur.norm_exp_le small, small]
    · rw [(shape hw).zero _ big, norm_zero, mul_zero, mul_zero]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (pulse_integral hw) (by have := hw.Lpos; positivity)

/-! ## Tail via interval transforms and the band-limited factor -/

theorem veil_tail {w : ℂ} (h : w ≠ 0) :
    ‖forth (veil R) w‖ ≤ 16 * L R * Real.exp (L R * |w.re|) *
      (8*k R/(L R * ‖w‖)) ^ k R := by
  have hs := scale_pos hw
  have hs' : (scale R : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have scaled : forth (veil R) w = |(scale R)⁻¹| •
      ∫ t : ℝ, Complex.exp (w / scale R * t) * V profile (pitch R) t := by
    rw [← Measure.integral_comp_mul_left]
    refine integral_congr_ae (.of_forall (fun t => ?_))
    dsimp only
    rw [Complex.ofReal_mul, ← mul_assoc (w / scale R), div_mul_cancel₀ _ hs']
    rfl
  rw [scaled, norm_smul, abs_of_pos (inv_pos.mpr hs), Real.norm_of_nonneg (by positivity)]
  grw [V_lap _ (valid hw) (div_ne_zero h hs')]
  rw [pitch_h, pitch_k, Complex.div_ofReal_re, abs_div, abs_of_pos hs,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
    show (pitch R).L = scale R * (16 * L R) by simp only [pitch, scale]; ring,
    mul_assoc (scale R), mul_assoc (scale R), inv_mul_cancel_left₀ hs.ne']
  have cancel (x : ℝ) : scale R * L R * (x / scale R) = L R * x := by field_simp
  rw [cancel, cancel]

theorem F_tail {z : ℂ} (hz : R/2 ≤ ‖z‖) :
    ‖F R z‖ ≤ L R * Real.exp (L R * |z.re|) * (R/(8*‖z‖)) ^ k R := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  have zn : 0 < ‖z‖ := by linarith
  obtain ⟨H,hH⟩ := (Box.tone_click hr).enhance
  have eqn : F R = H (forth (veil R)) :=
    hH.forth_mul (veil_smooth hw).continuous (veil_cpt hw)
  rw [eqn]
  refine (hH.norm_le (Box.diff_forth (veil_smooth hw).continuous (veil_cpt hw)).continuous z
    (b := 16 * L R * Real.exp (L R * |z.re|) * (64/75 * (R/(8*‖z‖))) ^ k R) ?_).trans ?_
  · intro v hv
    let w := z + Complex.I * v
    have vw : ‖z‖ * (3/4) ≤ ‖w‖ := by
      have : ‖z-w‖ = |v| := by simp [w]
      linarith [norm_le_norm_sub_add z w]
    have wn : 0 < ‖w‖ := by linarith
    refine (veil_tail hw (norm_pos_iff.mp wn)).trans ?_
    rw [show w.re = z.re by simp [w]]
    grw [k_upper hw, ← vw]
    rw [show 8 * (R*L R/100) / (L R * (‖z‖ * (3/4))) = 64/75 * (R/(8*‖z‖))
      by field_simp; ring]
  · rw [mul_pow]
    grw [pow_le_pow_of_le_one (by norm_num) (by norm_num) (k_large hw)]
    grw [show (64/75:ℝ)^30 ≤ 1/32 by norm_num]
    exact le_of_eq (by ring)

/-! ## Translate pulse to the sampling positions -/

/-- Spectral coefficient sampled at offset t (in [5L,7L]). -/
def spot (R t : ℝ) (z : ℂ) :=
  (Complex.exp (t*z) / (dial * L R)) * F R z

omit hw in
theorem dial_one : 1 ≤ dial :=
  Real.le_sqrt_of_sq_le (by linarith [Moment.one_le_Q])

variable {t : ℝ} (ht : t ∈ Icc (5 * L R) (7 * L R)) {z : ℂ} (hz : z.re ≤ 0)

include ht hz

theorem coeff_bound :
    ‖Complex.exp (t*z) / (dial * L R)‖ ≤ Real.exp (5 * L R * z.re) / L R := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hw.Lpos.le, Real.norm_of_nonneg (by linarith [dial_one]),
    Complex.norm_exp, show ((t : ℂ) * z).re = t*z.re by simp]
  exact div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht.1 hz)) hw.Lpos
    (le_mul_of_one_le_left hw.Lpos.le dial_one)

theorem spot_small :
    ‖spot R t z‖ ≤ 10^5/(R*L R) * Real.exp (4*L R*z.re) := by
  have hl := hw.Lpos
  have hr := hw.Rpos
  have j := F_iter hw 0 z
  rw [iteratedDeriv_zero, pow_zero, one_mul, abs_of_nonpos hz] at j
  rw [spot, norm_mul]
  grw [coeff_bound hw ht hz, j]
  rw [show 4*L R*z.re = 5*L R*z.re + L R * -z.re by ring, Real.exp_add]
  exact le_of_eq (by ring)

omit ht in
theorem gain_le : Real.exp (4*L R*z.re) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [hw.Lpos]) hz)

theorem spot_flat : ‖spot R t z‖ ≤ 10^5/(R*L R) :=
  (spot_small hw ht hz).trans (mul_le_of_le_one_right
    (by have := hw.Rpos; have := hw.Lpos; positivity) (gain_le hw hz))

theorem spot_tail (big : R/2 ≤ ‖z‖) :
    ‖spot R t z‖ ≤ (R/(8*‖z‖)) ^ k R := by
  have hl := hw.Lpos
  have hr := hw.Rpos
  rw [spot, norm_mul]
  grw [coeff_bound hw ht hz, F_tail hw big]
  rw [abs_of_nonpos hz, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hl.ne',
    ← Real.exp_add, show 5*L R*z.re + L R * -z.re = 4*L R*z.re by ring]
  exact mul_le_of_le_one_left (by positivity) (gain_le hw hz)

omit ht hz in
theorem spot_deriv :
    HasDerivAt (spot R t)
      (t * spot R t z + (Complex.exp (t*z)/(dial * L R)) * deriv (F R) z) z := by
  convert! ((((hasDerivAt_id' z).const_mul (t : ℂ)).cexp.div_const
    (dial * L R : ℂ)).mul (F_diff hw z).hasDerivAt) using 1
  unfold spot
  ring

theorem deriv_bound :
    ‖deriv (spot R t) z‖ ≤ 8*10^5/R := by
  have hl := hw.Lpos
  have hr := hw.Rpos
  have j := F_iter hw 1 z
  rw [iteratedDeriv_one, pow_one, abs_of_nonpos hz] at j
  rw [(spot_deriv hw).deriv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  grw [ht.2, spot_flat hw ht hz, coeff_bound hw ht hz, j]
  rw [← mul_assoc (_ / L R), ← mul_assoc (_ / L R), div_mul_cancel₀ _ hl.ne',
    ← Real.exp_add, show 5*L R*z.re + L R * -z.re = 4*L R*z.re by ring]
  grw [gain_le hw hz]
  exact le_of_eq (by field_simp; ring)

theorem spot_diff {w : ℂ} (hw' : w.re ≤ 0) :
    ‖spot R t z - spot R t w‖ ≤ (8*10^5/R)*‖z-w‖ :=
  (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => (spot_deriv hw).differentiableAt) (fun _ hx => deriv_bound hw ht hx) hw' hz

end

section

/-!
# The tapered kernel

Exact orchestra identity before tapering. Estimates on test entries. Work
in the closed left half-plane for observations; rows and entries after
tapering are defined (extended by zero) on the whole plane.
-/

variable {B R Y : ℝ} (hw : Wide R) (hB : 1 ≤ B) {z w : ℂ}

/-! ## Centering and tent taper -/

def center (Y : ℝ) (z : ℂ) : ℂ := z - Complex.I * Y

theorem center_re : (center Y z).re = z.re := by simp [center]
theorem center_im : (center Y z).im = z.im - Y := by simp [center]

def taper (B R Y : ℝ) (z : ℂ) :=
  if z.re ≤ 0 then
    (pitch R).tent (B * beta R Y) ((center Y z) / R)
  else 0

theorem taper_mem : taper B R Y z ∈ Icc 0 1 := by
  unfold taper
  split
  · exact tent_mem _
  · exact ⟨le_rfl, zero_le_one⟩

theorem taper_le : ‖(taper B R Y z : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg taper_mem.1]
  exact taper_mem.2

theorem pitch_depth : B * beta R Y / (pitch R).L = depth B R Y / R := by
  unfold pitch L depth
  dsimp only
  ring

include hw hB

theorem beta_large : 1 ≤ B * beta R Y :=
  one_le_mul_of_one_le_of_one_le hB (hw.one_le_beta _)

theorem taper_spec :
    (taper B R Y z ≠ 0 → z ∈ window B R Y) ∧
    (z ∈ box (depth B R Y / 2) (R/2) Y → taper B R Y z = 1) := by
  unfold taper
  split
  next hz =>
    have small : (center Y z / R).re ≤ 0 := by
      rw [Complex.div_ofReal_re, center_re]
      exact div_nonpos_of_nonpos_of_nonneg hz hw.Rpos.le
    obtain ⟨_,h,h'⟩ := taper_tent (valid hw) (beta_large hw hB (Y := Y)) _ small
    rw [pitch_depth, ← neg_div] at h
    rw [mul_comm 2, div_mul_eq_div_div, pitch_depth, div_right_comm, ← neg_div] at h'
    rw [Complex.div_ofReal_re, center_re, div_le_div_iff_of_pos_right hw.Rpos,
      Complex.div_ofReal_im, center_im, abs_div, abs_of_pos hw.Rpos, div_le_iff₀ hw.Rpos,
      show (pitch R).w = 1 by rfl] at h h'
    rw [one_mul] at h
    rw [one_div_mul_eq_div] at h'
    exact ⟨fun e => ⟨⟨(h e).1,hz⟩,(h e).2⟩,fun e => h' e.1.1 e.2⟩
  next hz => exact ⟨fun e => False.elim (e rfl),fun e => False.elim (hz e.1.2)⟩

theorem taper_diff (hz : z.re ≤ 0) (hw' : w.re ≤ 0) :
    ‖(taper B R Y z : ℂ) - taper B R Y w‖ ≤ 400 * L R * ‖z-w‖ := by
  have hr := hw.Rpos
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    taper, taper, ite_eq_left hz, ite_eq_left hw']
  grw [tent_diff (valid hw) (beta_large hw hB)]
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
    center, center, sub_sub_sub_cancel_right]
  simp only [pitch]
  exact le_of_eq (by field_simp; ring)

/-! ## Kernel before and after taper -/

omit hw hB

def bare (R Y : ℝ) : Row R :=
  fun z j => spot R (6 * L R - u R j) (center Y z)

def row (B R Y : ℝ) : Row R :=
  fun z j => taper B R Y z * bare R Y z j

theorem kernel_bare (i j) :
    kernel Y (bare R Y) z i j = spot R (shift R i j) (center Y z) := by
  change Complex.exp (u R i * (center Y z)) * bare R Y z j = _
  rw [bare, spot, spot, show shift R i j = u R i + (6*L R-u R j) by unfold shift; ring,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem kernel_row :
    kernel Y (row B R Y) z = (taper B R Y z : ℂ) • kernel Y (bare R Y) z := by
  ext i j : 2
  exact mul_left_comm _ _ _

include hw

theorem shift_mem (i j) : shift R i j ∈ Icc (5 * L R) (7 * L R) := by
  obtain ⟨i1,i2⟩ : u R i ∈ Icc 0 (L R) := hw.scale.u_mem i
  obtain ⟨j1,j2⟩ : u R j ∈ Icc 0 (L R) := hw.scale.u_mem j
  unfold shift
  exact ⟨by linarith,by linarith⟩

theorem bounded_row (hz : z ∈ window B R Y) (j) :
    ‖row B R Y z j‖ ≤ 10^8/(R*L R) := by
  obtain ⟨j1,j2⟩ : u R j ∈ Icc 0 (L R) := hw.scale.u_mem j
  have ht : 6*L R - u R j ∈ Icc (5 * L R) (7 * L R) := ⟨by linarith,by linarith⟩
  rw [row, bare, norm_mul]
  grw [taper_le, spot_flat hw ht (by rw [center_re]; exact hz.1.2), one_mul]
  exact div_le_div_of_nonneg_right (by norm_num) (mul_pos hw.Rpos hw.Lpos).le

include hB

theorem kernel_outside (hz : z ∉ window B R Y) : kernel Y (row B R Y) z = 0 := by
  have e : taper B R Y z = 0 :=
    not_ne_iff.mp (mt (taper_spec hw hB).1 hz)
  rw [kernel_row, e, Complex.ofReal_zero, zero_smul]

theorem kernel_test (i j) :
    Test (window B R Y) (10^8/(R*L R)) (10^8/R)
      (fun z => kernel Y (row B R Y) z i j) := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  have ht := shift_mem hw i j
  constructor
  · intro z hz
    rw [kernel_outside hw hB hz]; rfl
  · intro z
    by_cases hz : z ∈ window B R Y
    · rw [kernel_row, Matrix.smul_apply, smul_eq_mul, norm_mul, kernel_bare]
      have hz' : (center Y z).re ≤ 0 := by rw [center_re]; exact hz.1.2
      grw [taper_le, spot_flat hw ht hz', one_mul]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · rw [kernel_outside hw hB hz, Matrix.zero_apply, norm_zero]
      positivity
  · intro z w hz hw'
    simp only [kernel_row, Matrix.smul_apply, smul_eq_mul, kernel_bare]
    have ez : (center Y z).re ≤ 0 := by rwa [center_re]
    have ew : (center Y w).re ≤ 0 := by rwa [center_re]
    grw [product_error, taper_diff hw hB hz hw', spot_flat hw ht ez, taper_le,
      spot_diff hw ht ez ew]
    rw [center, center, sub_sub_sub_cancel_right]
    apply le_trans (b := (408*10^5)/R * ‖z-w‖)
    · exact le_of_eq (by field_simp; ring)
    · gcongr; norm_num

/-! ## Orchestra identity and error series -/

omit hw hB

open BSD.P1 in
theorem lap_probe (i j) :
    lap (probe R Y (pulse R) i j) z = kernel Y (bare R Y) z i j := by
  have e : probe R Y (pulse R) i j = fun t : ℝ => ((dial : ℂ) * L R)⁻¹ *
      (Complex.exp ((-(Complex.I*Y))*t) * pulse R (t-shift R i j)) := by
    funext t; rw [probe, neg_mul]; ring
  rw [kernel_bare, spot, center, F]
  change laplace _ _ = _ * laplace _ _
  rw [e, laplace_const_mul, laplace_mul_exp (fun t => pulse R (t-shift R i j)),
    laplace_shift, ← sub_eq_add_neg, mul_comm (z-_)]
  ring

variable {I : Type} [Fintype I] (X : I → Voice) (a : I → ℂ)

include hw

theorem hasSum_bare :
    HasSum (fun z => mix X a z • kernel Y (bare R Y) z) (orchestra X R Y (pulse R) a) := by
  refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← lap_probe]
  have range := hw.probe_range Y (shape hw) i j
  apply mix_pulse
  · unfold probe
    have := pulse_smooth hw
    have : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  · exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) range
  · exact range.trans (fun _ ht => lt_of_lt_of_le (by linarith [hw.Lpos]) ht.1)

include hB

theorem hasSum_row :
    HasSum (fun z => mix X a z • kernel Y (row B R Y) z)
      (exactMatrix Y (row B R Y) (mix X a)) := by
  refine (summable_of_hasFiniteSupport
    ((mix_compact X a _ (compact_window B R Y)).subset ?_)).hasSum
  intro z hz
  exact ⟨by_contra (fun h => hz (by dsimp only; rw [kernel_outside hw hB h, smul_zero])),
    fun h => hz (by dsimp only; rw [h, zero_smul])⟩

/-- Contribution of a single pole to tapering error. -/
def loss (B R Y : ℝ) (ρ : ℂ → ℂ) (z : ℂ) :=
  (ρ z * ((taper B R Y z : ℂ) - 1)) • kernel Y (bare R Y) z

theorem hasSum_loss :
    HasSum (loss B R Y (mix X a))
      (exactMatrix Y (row B R Y) (mix X a) - orchestra X R Y (pulse R) a) := by
  have s := (hasSum_row hw hB X a (Y := Y)).sub (hasSum_bare hw X a (Y := Y))
  unfold loss
  simpa only [mul_sub, mul_one, sub_smul, mul_smul, kernel_row] using s

/-! ## Loss envelope

Use height charge for the entire contribution from heights outside the
inner half (so also pays for any depth taper there), and depth charge for
what's left.
-/

def radial (Y : ℝ) (ρ : ℂ → ℂ) (z : ℂ) :=
  ‖ρ z‖ / (1 + ‖center Y z‖)^3

def stripe (R Y : ℝ) (ρ : ℂ → ℂ) (z : ℂ) :=
  (if |z.im-Y| ≤ R then ‖ρ z‖ else 0) / (1 + |z.re|)^3

def envelope (B R Y : ℝ) (ρ : ℂ → ℂ) (z : ℂ) :=
  R^3 / 4^(k R) * radial Y ρ z +
    (10^6/(R*L R)*Real.exp (-(L R * depth B R Y))) * stripe R Y ρ z

omit hB in
theorem envelope_nonneg {ρ} : 0 ≤ envelope B R Y ρ z := by
  have := hw.Lpos
  have := hw.Rpos
  unfold envelope radial stripe
  split <;> positivity

omit hB in
theorem radial_fee {r : ℝ} (hr : R/2 ≤ r) :
    (R/(8*r))^k R ≤ R^3 / 4^(k R) / (1+r)^3 := by
  have := hw.Rpos
  have : 1 ≤ r := by linarith [R_large hw]
  have : 0 < r := by linarith
  have e : R/(2*r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [show R/(8*r) = R/(2*r)/4 by ring, div_pow, div_right_comm (R^3), ← div_pow R (1+r)]
  grw [pow_le_pow_of_le_one (by positivity) e
    (show 3 ≤ k R by exact (by decide : 3 ≤ 30).trans (k_large hw))]
  gcongr; linarith

omit hB in
theorem stripe_fee {x : ℝ} (hx : x ≤ 0) (hd : x ≤ -(depth B R Y / 2)) :
    Real.exp (4*L R*x) ≤ Real.exp (-(L R * depth B R Y)) * (10/(1+|x|)^3) := by
  have deep : 4*L R*x ≤ -(L R * depth B R Y) + -(2*|x|) := by
    rw [abs_of_nonpos hx]
    linarith [mul_le_mul_of_nonneg_left hd hw.Lpos.le,
      mul_le_mul_of_nonpos_right hw.one_le_L hx]
  grw [deep]
  rw [Real.exp_add, Real.exp_neg (2*_)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  grw [show 1+|x| ≤ 2*Real.exp (2*|x|/3) by
    linarith [Real.add_one_le_exp (2*|x|/3), abs_nonneg x]]
  rw [mul_pow, ← Real.exp_nat_mul, show (↑(3:ℕ):ℝ)*(2*|x|/3)=2*|x| by push_cast; ring]
  gcongr; norm_num

theorem loss_entry {ρ : ℂ → ℂ} (left : ρ z ≠ 0 → z.re ≤ 0) (i j) :
    ‖loss B R Y ρ z i j‖ ≤ envelope B R Y ρ z := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  have ht := shift_mem hw i j
  rw [loss, Matrix.smul_apply, smul_eq_mul, kernel_bare]
  by_cases hρ : ρ z = 0
  · rw [hρ, zero_mul, zero_mul, norm_zero]
    exact envelope_nonneg hw
  by_cases htaper : taper B R Y z = 1
  · rw [htaper, Complex.ofReal_one, sub_self, mul_zero, zero_mul, norm_zero]
    exact envelope_nonneg hw
  have hz : (center Y z).re ≤ 0 := by rw [center_re]; exact left hρ
  have small : ‖(taper B R Y z : ℂ)-1‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    obtain ⟨e,f⟩ := taper_mem (B := B) (R := R) (Y := Y) (z := z)
    exact ⟨by linarith, by linarith⟩
  rw [norm_mul, norm_mul]
  grw [small, mul_one]
  unfold envelope radial stripe
  rcases le_or_gt |z.im - Y| (R/2) with h|h
  · have hd : z.re ≤ -(depth B R Y / 2) :=
      le_of_not_gt (fun g => htaper ((taper_spec hw hB).2 ⟨⟨g.le,left hρ⟩,h⟩))
    apply le_add_of_nonneg_of_le (by positivity)
    rw [ite_eq_left (show |z.im-Y| ≤ R by linarith)]
    grw [spot_small hw ht hz]
    rw [center_re]
    grw [stripe_fee hw (left hρ) hd]
    exact le_of_eq (by ring)
  · have hfar : R/2 ≤ ‖center Y z‖ :=
      h.le.trans (by rw [← center_im]; exact Complex.abs_im_le_norm _)
    refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
    grw [spot_tail hw ht hz hfar, radial_fee hw hfar]
    exact le_of_eq (by ring)

end


def Cloudy (C : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∀ y d : ℝ, 1 + Real.log (2+|y|) ≤ d →
    ∀ s : Finset ℂ, (∀ z ∈ s, ‖center y z‖ ≤ d) →
      ∑ z ∈ s, ‖ρ z‖ ≤ C * d^2

theorem cloudy_ball {I : Type} [Fintype I] (X : I → Voice) {H : ℝ} (hH : 1 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a, h X a ≤ H → Cloudy C (mix X a) := by
  choose D hD disk using fun k => (mix_cloud X (pitchKey X k)).disk
  have : 0 < H := by linarith
  refine ⟨1 + ∑ k, H * D k, le_add_of_nonneg_right
    (Finset.sum_nonneg (fun k _ => mul_nonneg this.le (hD k))), ?_⟩
  intro a ha y d hd s hs
  calc
    _ ≤ ∑ z ∈ s, ∑ k, H * ‖mix X (pitchKey X k) z‖ :=
      Finset.sum_le_sum fun z _ => by
        rw [mix_pitchKey]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((note_bound ..).trans ha)
            (norm_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_comm, add_mul, Finset.sum_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      exact Finset.sum_le_sum fun k _ => by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left (disk k y d hd s fun z hz => by
          rw [dist_eq_norm]; exact hs z hz) this.le

variable {R Y C : ℝ} {ρ : ℂ → ℂ} (hw : Wide R) (hc : 1 ≤ C) (cloud : Cloudy C ρ)

include hw

theorem large_m : 1 ≤ m R Y := by
  linarith [hw.logR, hw.logR_le Y]

theorem radius_ok {y : ℝ} (hy : |y-Y| ≤ R) :
    1 + Real.log (2+|y|) ≤ 2 * m R Y := by
  rw [two_mul]
  refine add_le_add (large_m hw) (Real.log_le_log (by positivity) ?_)
  linarith [abs_abs_sub_abs_le_abs_sub y Y, le_abs_self (|y|-|Y|)]

include hc cloud

theorem radial_cost (s : Finset ℂ) :
    ∑ z ∈ s, radial Y ρ z ≤ 16 * (C * (2 * m R Y)^2) := by
  have hm := large_m (Y := Y) hw
  have : 0 < C := by linarith
  apply Recovery.Box.third_moment (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (by positivity)
  intro d hd s hs
  rw [mul_assoc, ← mul_pow]
  refine cloud Y _ ((radius_ok (Y := Y) hw ?_).trans ?_) s (fun z hz => (hs z hz).trans ?_)
  · simpa using hw.Rpos.le
  · exact le_mul_of_one_le_right (by linarith) hd
  · exact le_mul_of_one_le_left (by linarith) (by linarith)

/-- Box mass, in particular with d=m+j as in (15-mass). -/
theorem depth_mass {d : ℝ} (hd : m R Y ≤ d)
    (s : Finset ℂ) (hs : ∀ z ∈ s, |z.re| ≤ d ∧ |z.im-Y| ≤ R) :
    ∑ z ∈ s, ‖ρ z‖ ≤ 9 * C * (2*R+d)*d := by
  let t := Finset.range (⌊2*R/d⌋₊ + 1)
  let idx (z : ℂ) := ⌊(z.im-(Y-R))/d⌋₊
  have hr := hw.Rpos
  have dp := (hw.mpos Y).trans_le hd
  have : 0 < C := by linarith
  have maps : ∀ z ∈ s, idx z ∈ t := by
    intro z hz
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    gcongr
    linarith [(abs_le.mp (hs z hz).2).2]
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply le_trans (b := ∑ _i ∈ t, C*(3*d)^2)
  · refine Finset.sum_le_sum fun i hi => ?_
    have low : 0 ≤ i*d := by positivity
    have high : i*d ≤ 2*R := (le_div_iff₀ dp).mp ((Nat.cast_le.mpr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (Nat.floor_le (by positivity)))
    apply cloud (Y-R+i*d) _ ((radius_ok (Y := Y) hw (abs_le.mpr
      ⟨by linarith,by linarith⟩)).trans (by linarith))
    intro z hz
    obtain ⟨hz',hz''⟩ := Finset.mem_filter.mp hz
    obtain ⟨re,im⟩ := hs z hz'
    have num : 0 ≤ z.im-(Y-R) := by linarith [(abs_le.mp im).1]
    have lo : i*d ≤ z.im-(Y-R) := by
      rw [← hz'', ← le_div_iff₀ dp]
      exact Nat.floor_le (by positivity)
    have hi : z.im-(Y-R) < (i+1:ℝ)*d := by
      rw [← hz'', ← div_lt_iff₀ dp]
      exact Nat.lt_floor_add_one _
    have im' : |z.im-(Y-R+i*d)| ≤ d := abs_le.mpr ⟨by linarith,by linarith⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [center_re, center_im]
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
    grw [Nat.floor_le (by positivity)]
    exact le_of_eq (by field_simp; ring)

theorem normalized_mass {q : ℝ} (hq : 1 ≤ q)
    (s : Finset ℂ) (hs : ∀ z ∈ s, |z.re| ≤ m R Y * q ∧ |z.im-Y| ≤ R) :
    ∑ z ∈ s, ‖ρ z‖ ≤
      (2700*C * (R*L R) * Real.exp (2*beta R Y)) * q^2 := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  have hm := hw.mpos Y
  have : 0 < C := by linarith
  have qp : 0 < q := by linarith
  have m_le : m R Y ≤ Real.exp (beta R Y) * Real.log R := by
    rw [hw.exp_beta, mul_assoc, div_mul_cancel₀ _ hw.logRpos.ne']
    exact le_mul_of_one_le_left hm.le (Real.one_le_exp zero_le_one)
  have m_le' : m R Y ≤ R * Real.exp (beta R Y) := m_le.trans (by
    rw [mul_comm]
    gcongr; exact Real.log_le_self hr.le)
  have add : 2*R + m R Y * q ≤ 3 * R * Real.exp (beta R Y) * q := by
    grw [m_le']
    have e := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (hw.beta_pos Y).le) hq
    linarith [mul_le_mul_of_nonneg_left e hr.le]
  refine (depth_mass hw hc cloud (le_mul_of_one_le_right hm.le hq) s hs).trans ?_
  grw [add, m_le]
  rw [two_mul, Real.exp_add, L]
  exact le_of_eq (by ring)

theorem stripe_cost (s : Finset ℂ) :
    ∑ z ∈ s, stripe R Y ρ z ≤
      16 * (2700*C * (R*L R) * Real.exp (2*beta R Y)) := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  have : 0 < C := by linarith
  unfold stripe
  refine Recovery.Box.third_moment (fun z => abs_nonneg z.re) ?_ (by positivity) ?_ s
  · intro z; split <;> positivity
  intro q hq s hs
  rw [← Finset.sum_filter]
  apply normalized_mass hw hc cloud hq
  intro z hz
  obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
  exact ⟨(hs z hz).trans (le_mul_of_one_le_left (by linarith) (large_m hw)), h⟩

omit hw hc cloud

theorem depth_le {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ R in atTop, ∀ Y, depth B R Y ≤ m R Y := by
  filter_upwards [eventually_wide, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop B)] with R hw hb Y
  have e := (hw.beta_le Y).trans (div_le_self (hw.mpos Y).le (hB.trans hb))
  rw [depth, div_le_iff₀' hw.logRpos]
  exact mul_le_mul hb e (hw.beta_pos Y).le hw.logRpos.le

theorem mass_ball {I : Type} [Fintype I] (X : I → Voice) {H B : ℝ}
    (hH : 1 ≤ H) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ Y, Mass X H C B R Y := by
  obtain ⟨C,hc,cloud⟩ := cloudy_ball X hH
  refine ⟨2700*C,by linarith,?_⟩
  filter_upwards [eventually_wide,depth_le hB] with R hw hd Y a ha s hs
  refine (normalized_mass (Y := Y) hw hc (cloud a ha) le_rfl s ?_).trans (by simp)
  intro z hz
  obtain ⟨⟨zl,zu⟩,zi⟩ := hs hz
  exact ⟨abs_le.mpr ⟨by linarith [hd Y], by linarith [hw.mpos Y]⟩,zi⟩

/-! ## Final localization costs -/

def height (C R Y : ℝ) := 64*C * (R^3 * (m R Y)^2 / 4^(k R))

def wall (C B R Y : ℝ) :=
  (10^6 * 16 * 2700 * C) * Real.exp ((2-B/100) * beta R Y)

include hw hc cloud

theorem cost (B : ℝ) (s : Finset ℂ) :
    ∑ z ∈ s, envelope B R Y ρ z ≤ height C R Y + wall C B R Y := by
  have hr := hw.Rpos
  have hl := hw.Lpos
  unfold envelope
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  grw [radial_cost hw hc cloud, stripe_cost hw hc cloud]
  apply le_of_eq
  congr 1
  · unfold height; ring
  · rw [wall, hw.L_depth, show (2-B/100) * beta R Y =
      -(B*beta R Y/100) + 2*beta R Y by ring, Real.exp_add]
    field_simp

omit cloud

theorem height_decay (e : Eligible R Y) : height C R Y ≤ 64*C/R := by
  have hr := hw.Rpos
  have hm := hw.mpos Y
  have : 0 < C := by linarith
  rw [height, div_eq_mul_one_div (64*C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hr, one_mul]
  have low : (k R : ℝ) ≤ ↑(k R) * Real.log 4 :=
    le_mul_of_one_le_right (by positivity) ((Real.le_log_iff_exp_le (by norm_num)).mpr
      (by linarith [Real.exp_one_lt_d9]))
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  apply le_trans _ low
  unfold Eligible at e
  unfold k L
  push_cast
  refine le_trans ?_ (Nat.sub_one_lt_floor _).le
  linarith [mul_le_mul_of_nonneg_right (R_large hw) hw.logRpos.le, hw.logR]

omit hw

theorem small {t : ℝ} (ht : 0 < t) :
    ∀ᶠ B in atTop, ∀ᶠ R in atTop, ∀ Y, Eligible R Y →
      height C R Y + wall C B R Y ≤ t := by
  let p := 10^6 * 16 * 2700 * C
  have hp : 0 < p := by
    unfold p
    have : 0 < C := by linarith
    positivity
  filter_upwards [eventually_ge_atTop (100 * (2 + |Real.log (t/2/p)|))] with B hB
  have big : 200 ≤ B := by linarith [abs_nonneg (Real.log (t/2/p))]
  filter_upwards [eventually_wide, eventually_ge_atTop (64*C/(t/2))] with R hw r Y e
  apply le_trans _ (add_halves t).le
  refine add_le_add ((height_decay hw hc e).trans ?_) ?_
  · rwa [div_le_comm₀ hw.Rpos (by positivity)]
  · change p * Real.exp _ ≤ _
    rw [← le_div_iff₀' hp, ← Real.le_log_iff_exp_le (by positivity)]
    refine le_trans (b := 2-B/100) ?_ ?_
    · simpa using mul_le_mul_of_nonpos_left (hw.one_le_beta Y)
        (by linarith : 2-B/100 ≤ 0)
    · linarith [neg_abs_le (Real.log (t/2/p))]

omit hc

/-! ## Localization for every-center recovery -/

public theorem taperedProof : Tapered := by
  refine ⟨fun X => mass_ball X, pulse, row, 10^8, by norm_num, ?_⟩
  intro I _ X H t hH ht
  obtain ⟨c,hc,cloud⟩ := cloudy_ball X hH
  filter_upwards [eventually_ge_atTop 1, small hc ht] with B hB h
  filter_upwards [h,eventually_wide] with R h hw Y hy
  refine ⟨shape hw, kernel_test hw hB, fun _ => bounded_row hw, fun a ha => ?_⟩
  have g := hasSum_loss (Y := Y) hw hB X a
  refine le_of_tendsto (continuous_nuclear.tendsto _ |>.comp g) (.of_forall fun s => ?_)
  exact (nuclear_sum s _).trans ((Finset.sum_le_sum (fun z _ => nuclear_of_rank_one
    (by rw [loss, kernel, ← Matrix.smul_vecMulVec]; exact Matrix.rank_vecMulVec_le ..)
    (envelope_nonneg hw)
    (loss_entry hw hB (mix_left X a z)))).trans
    ((cost hw hc (cloud a ha) B s).trans (h Y hy)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Prism
