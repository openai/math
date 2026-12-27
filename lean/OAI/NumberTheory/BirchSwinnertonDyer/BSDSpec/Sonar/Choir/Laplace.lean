module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Time
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Blur.ChoirBlur
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Laplace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Laplace transform bounds

Core window; tilted and band-limited kernel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

open BSD.P1

variable (P : Profile) {q : Pitch} (hq : q.Valid)

private theorem wave_int {f : ℝ → ℝ} (cf : Continuous f) (kf : HasCompactSupport f) (z : ℂ) :
    Integrable (fun t : ℝ => Complex.exp (z*t) * f t) :=
  ((show Continuous (fun t : ℝ => Complex.exp (z*t)) by fun_prop).mul
    (Complex.continuous_ofReal.comp cf)).integrable_of_hasCompactSupport
      (kf.comp_left Complex.ofReal_zero).mul_left

private theorem K_eq (u : ℝ) :
    K P q u = (fun z => laplace (fun t => ↑(psi P q (t-u))) z / Real.sqrt q.L) := rfl

private theorem K_eq' (u : ℝ) (z : ℂ) :
    K P q u z = Complex.exp (z*u) * Blur.laplace (psi P q) z / Real.sqrt q.L := by
  rw [K_eq]
  dsimp only
  rw [laplace_shift (fun t => ↑(psi P q t))]
  rfl

theorem K_shift (u : ℝ) (z : ℂ) : K P q u z = Complex.exp (z*u) * K P q 0 z := by
  rw [K_eq', K_eq', Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_div_assoc]

section

include hq

private theorem psi_at (u : ℝ) (z : ℂ) :
    LaplaceAt (fun t => ↑(psi P q (t-u))) z :=
  .of_forall fun _ => wave_int (psi_shift_cont P hq u) (psi_shift_compact P hq u) _

theorem K_analytic (u : ℝ) (z : ℂ) : AnalyticAt ℂ (K P q u) z :=
  (psi_at P hq u z).analyticAt.div_const

private theorem psi_weight {s u : ℝ} (hu : u ∈ q.range) (m : ℕ)
    {z : ℂ} (hz : z.re ≤ 0) :
    ‖(s : ℂ)^m * Complex.exp (z*s) * psi P q (s-u)‖ ≤
      (3*q.L)^m * Real.exp (z.re*(u-q.h)) * |psi P q (s-u)| := by
  rw [mul_assoc, norm_mul, norm_pow, Complex.norm_real, laplace_kernel_norm, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  rcases le_or_gt |s-u| q.h with hs|hs
  · obtain ⟨sl,sr⟩ := abs_le.mp hs
    have sb : |s| ≤ 3*q.L := by
      obtain ⟨ul,ur⟩ := hu
      rw [Pitch.h] at sl sr
      rw [abs_le]; constructor <;> linarith only [ul,ur,sl,sr]
    have e := mul_le_mul_of_nonpos_left (by linarith only [sl] : u-q.h ≤ s) hz
    have := hq.L_pos
    gcongr
  · rw [psi_zero P hq hs, abs_zero, mul_zero, mul_zero]

end

theorem Pitch.Valid.sqrt_D : q.Valid → Real.sqrt q.D = Real.sqrt q.w * Real.sqrt q.L :=
  fun h => Real.sqrt_mul h.w_pos.le _

theorem K_derivs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ u ∈ q.range, ∀ z : ℂ, z.re ≤ 0 → ∀ m : ℕ,
      ‖iteratedDeriv m (K P q u) z‖ ≤
        (3*q.L)^m * (C / Real.sqrt q.D) * Real.exp (z.re*(u-q.h)) := by
  obtain ⟨C,hC,hc⟩ := psi_L1 P
  refine ⟨C,hC,fun q hq u hu z hz m => ?_⟩
  have h := norm_integral_le_of_norm_le ((psi_shift_int P hq u).abs.const_mul _)
    (.of_forall (fun s => psi_weight P hq hu m hz (s := s)))
  rw [K_eq, iteratedDeriv_div_const, (psi_at P hq u z).iterated_eq, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_const_mul, integral_sub_right_eq_self (fun s => |psi P q s|)] at h
  have := hq.L_pos
  grw [h, hc hq]
  rw [hq.sqrt_D, div_mul_eq_div_div]
  exact le_of_eq (by ring)


theorem K_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ u ∈ q.range, ∀ z : ℂ, z.re ≤ 0 →
      ‖K P q u z‖ ≤ (C / Real.sqrt q.D) * Real.exp (z.re*(u-q.h)) := by
  obtain ⟨C,hC,hc⟩ := K_derivs P
  exact ⟨C,hC,fun _ hq u hu z hz => by simpa using hc hq u hu z hz 0⟩

section

include hq

private theorem core_transform (z : ℂ) :
    ‖Blur.laplace (core P q) z‖ ≤ q.L * Real.exp (5*q.h/8 * |z.re|) := by
  let r := 5*q.h/8
  have r₀ : 0 ≤ r := by have := hq.h_pos; unfold r; positivity
  rw [Blur.laplace, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-r) r) ?_,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self r₀)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (r*|z.re|)) ?_).trans ?_
  · rw [uIoc_of_le (neg_le_self r₀)]
    intro t ht
    obtain ⟨l,s⟩ := core_mem P hq t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg l]
    grw [s, mul_one]
    exact Blur.norm_exp_le (abs_le.mpr ⟨ht.1.le,ht.2⟩) z
  · rw [mul_comm, abs_of_nonneg (by linarith)]
    gcongr
    dsimp [r, Pitch.h]; linarith [hq.L_pos]
  · intro t ht
    rw [core_zero P hq (not_le.mp fun h => ht (abs_le.mp h)), Complex.ofReal_zero, mul_zero]



theorem V_lap {z : ℂ} (hz : z ≠ 0) :
    ‖∫ t : ℝ, Complex.exp (z*t) * V P q t‖ ≤
      q.L * Real.exp (q.h * |z.re|) * (8*q.k/(q.h*‖z‖)) ^ q.k := by
  change ‖Blur.laplace _ _‖ ≤ _
  rw [V, Blur.laplace_mist hq.step_pos
    (wave_int (core_smooth P hq).continuous (compact_of_zero (fun _ => core_zero P hq)) z),
    norm_mul, norm_pow]
  have := hq.L_pos
  have := hq.h_pos
  grw [core_transform P hq, Blur.sinhc_pow_le hq.step_pos hz]
  rw [hq.steps, div_mul_eq_div_div, one_div, inv_div, ← div_mul_eq_div_div,
    ← mul_assoc, mul_assoc q.L, ← Real.exp_add, ← add_mul]
  gcongr
  linarith

private theorem V_transform {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : d/2 ≤ ‖z‖) :
    ‖Blur.laplace (V P q) z‖ ≤
      q.L * Real.exp (q.h * |z.re|) * (q.w/(8*d)) ^ q.k := by
  have hn := (half_pos hd).trans_le hz
  refine (V_lap P hq (norm_pos_iff.mp hn)).trans ?_
  have hw := hq.w_pos
  have := hq.h_pos
  have := hq.L_pos
  rw [div_mul_eq_div_div]
  grw [hq.k_ratio, ← hz]
  rw [div_div_eq_mul_div, div_mul_eq_div_div q.w 8]
  gcongr
  linarith

private theorem V_band {z : ℂ} (hz : q.w/2 ≤ ‖z‖) {ξ : ℝ} (hξ : |ξ| ≤ 1/16) :
    ‖∫ t : ℝ, Complex.exp ((Complex.I * ξ) * ↑(q.w*t : ℝ)) *
        (Complex.exp (z*t) * V P q t)‖ ≤
      q.L * Real.exp (q.h * |z.re|) * (q.w/(8*‖z‖)) ^ q.k := by
  let v := (Complex.I * ξ) * q.w
  have hv : ‖v‖ ≤ 1/16 * q.w := by
    simpa [v, abs_of_pos hq.w_pos] using mul_le_mul_of_nonneg_right hξ hq.w_pos.le
  have hp : ‖z‖ / 2 ≤ ‖v+z‖ := by
    linarith [norm_sub_le (v+z) v, show ‖v+z-v‖ = ‖z‖ by rw [add_sub_cancel_left], hq.w_pos]
  have t := V_transform P hq ((half_pos hq.w_pos).trans_le hz) hp
  rw [show (v+z).re = z.re by simp [v, Complex.mul_re]] at t
  simpa only [Blur.laplace, add_mul, Complex.exp_add, v, mul_assoc, Complex.ofReal_mul] using t

end

private theorem formula_kernel (z : ℂ) :
    Blur.laplace (psi P q) z =
      ↑(gain P q * Real.sqrt q.w : ℝ) *
        ∫ t : ℝ, (P.p (q.w*t) : ℂ) * (Complex.exp (z*t) * V P q t) := by
  rw [← integral_const_mul, Blur.laplace]
  refine integral_congr_ae (.of_forall (fun t => ?_))
  dsimp only [psi, raw]
  simp only [Complex.ofReal_mul]
  ac_rfl

private theorem kernel_transform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ z : ℂ, q.w/2 ≤ ‖z‖ →
      ‖Blur.laplace (psi P q) z‖ ≤ C * Real.sqrt q.w *
        (q.L * Real.exp (q.h * |z.re|) * (q.w/(8*‖z‖)) ^ q.k) := by
  obtain ⟨B,hB,hb⟩ := gain_le P
  obtain ⟨C,hC,hc⟩ := P.band_test
  refine ⟨B*C, by positivity, fun q hq z hz => ?_⟩
  have h := hc q.w _ (wave_int (V_smooth P hq).continuous
    (compact_of_zero (fun _ => V_zero P hq)) z) _ (fun _ => V_band P hq hz)
  rw [formula_kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (gain_pos P hq).le (Real.sqrt_nonneg _))]
  grw [hb hq, h]
  exact le_of_eq (by ac_rfl)

/-- Improved gain in the tail after band-limiting and repeated blurring. -/
theorem K_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ u : ℝ, ∀ z : ℂ, z.re ≤ 0 → q.w/2 ≤ ‖z‖ →
      ‖K P q u z‖ ≤ C * Real.sqrt q.D * Real.exp (z.re*(u-q.h)) *
        (q.w/(8*‖z‖)) ^ q.k := by
  obtain ⟨C,hC,hc⟩ := kernel_transform P
  refine ⟨C,hC,fun q hq u z hz hd => ?_⟩
  rw [K_eq', norm_div, laplace_kernel_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  grw [hc hq z hd]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hq.L_pos), hq.sqrt_D,
    show z.re * (u - q.h) = z.re*u + q.h*|z.re| by rw [abs_of_nonpos hz]; ring, Real.exp_add]
  rw [← Real.mul_self_sqrt hq.L_pos.le] -- under sqrt too
  apply le_of_eq
  simp only [Real.sqrt_mul_self (Real.sqrt_nonneg q.L)]
  ac_rfl

section tent

private def clip (x : ℝ) := min 1 (max 0 x)

private theorem clip_mem (x) : clip x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private theorem clip_pos {x} (h : clip x ≠ 0) : 0 < x := by
  by_contra! hn
  exact h (by simp [clip, hn])

private theorem clip_one {x} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right ..))

private theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| :=
  (abs_min_sub_min_le_max ..).trans (max_le (by simp)
    ((abs_max_sub_max_le_max ..).trans (by simp)))

variable {B : ℝ}

private theorem tent_clip (z : ℂ) :
    q.tent B z = clip (2 + (2*q.L/B) * z.re) * clip (2 - (2/q.w) * |z.im|) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  rfl

theorem tent_mem (z : ℂ) : q.tent B z ∈ Icc 0 1 := by
  rw [tent_clip]
  exact ⟨mul_nonneg (clip_mem _).1 (clip_mem _).1,
    (mul_le_of_le_one_left (clip_mem _).1 (clip_mem _).2).trans (clip_mem _).2⟩

theorem tent_continuous : Continuous (q.tent B) := by
  unfold Pitch.tent
  fun_prop


private theorem norm_clip (x) : ‖clip x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (clip_mem x).1]
  exact (clip_mem x).2

theorem product_error {R : Type*} [NormedRing R] (a a' b b' : R) :
    ‖a*b - a'*b'‖ ≤ ‖a-a'‖ * ‖b‖ + ‖a'‖ * ‖b-b'‖ := by
  rw [show a*b - a'*b' = (a-a')*b + a'*(b-b') by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))

include hq

theorem taper_tent (hB : 1 ≤ B) : q.Taper B (q.tent B) := by
  intro z _
  refine ⟨tent_mem _, ?_⟩
  change ((clip _ * clip _ ≠ 0) → _) ∧ (_ → _ → clip _ * clip _ = 1)
  have hb := zero_lt_one.trans_le hB
  constructor
  · intro h
    have l := clip_pos (left_ne_zero_of_mul h)
    have r := clip_pos (right_ne_zero_of_mul h)
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hb] at l
    rw [sub_pos, div_lt_iff₀ hq.w_pos] at r
    rw [← neg_div, div_le_iff₀ hq.L_pos]
    constructor <;> linarith
  · intro l r
    rw [← neg_div, div_le_iff₀ (mul_pos (by norm_num) hq.L_pos)] at l
    rw [clip_one, clip_one, one_mul]
    · rw [le_sub_comm, div_le_iff₀ hq.w_pos]
      linarith
    · rw [← sub_le_iff_le_add', le_div_iff₀ hb]
      linarith

theorem tent_diff (hB : 1 ≤ B) (z v : ℂ) :
    |q.tent B z - q.tent B v| ≤ 4*q.L * ‖z-v‖ := by
  have hb := zero_lt_one.trans_le hB
  have hl := hq.L_pos
  have hw := hq.w_pos
  have l : |2*q.L/B| ≤ 2*q.L := by
    rw [abs_of_pos (by positivity)]
    exact div_le_self (by positivity) hB
  have r : |2/q.w| ≤ 2*q.L := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hw]
    have := hq.large
    unfold Pitch.D at this
    linarith only [this]
  rw [tent_clip, tent_clip, ← Real.norm_eq_abs]
  grw [product_error, norm_clip, norm_clip, mul_one, one_mul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  grw [clip_lip, clip_lip]
  rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm ((2/q.w) * _),
    ← mul_sub, ← mul_sub, abs_mul, abs_mul]
  grw [l, r, abs_abs_sub_abs_le_abs_sub]
  rw [← Complex.sub_re, ← Complex.sub_im]
  grw [Complex.abs_re_le_norm, Complex.abs_im_le_norm]
  exact le_of_eq (by ring)

end tent


include hq in
theorem Pitch.Valid.exp_shift {u : ℝ} (hu : u ∈ q.range) {x : ℝ} (hx : x ≤ 0) :
    Real.exp (x*(u-q.h)) ≤ 1 := by
  rw [Real.exp_le_one_iff, Pitch.h]
  exact mul_nonpos_of_nonpos_of_nonneg hx (by linarith [hu.1,hq.L])

private theorem K_regular :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid →
      ∀ u ∈ q.range, ∀ z : ℂ, z.re ≤ 0 →
      ‖K P q u z‖ ≤ C / Real.sqrt q.D ∧
      ∀ v : ℂ, v.re ≤ 0 →
        ‖K P q u z - K P q u v‖ ≤ 3*q.L * (C / Real.sqrt q.D) * ‖z-v‖ := by
  obtain ⟨C,hC,hc⟩ := K_derivs P
  refine ⟨C,hC,fun q hq u hu z hz => ?_⟩
  have := hq.L_pos
  have der (z : ℂ) (hz : z.re ≤ 0) (m : ℕ) :
      ‖iteratedDeriv m (K P q u) z‖ ≤ (3*q.L)^m * (C / Real.sqrt q.D) := by
    grw [hc hq u hu z hz, hq.exp_shift hu hz, mul_one]
  exact ⟨by simpa using der z hz 0, fun v hv =>
    (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (K_analytic P hq u t).differentiableAt)
      (fun t ht => by simpa using der t ht 1) hv hz⟩


theorem tapered_regular :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃q : Pitch⦄, q.Valid → ∀ B, 1 ≤ B →
      ∀ u ∈ q.range, ∀ z : ℂ, z.re ≤ 0 →
      ‖q.tent B z * K P q u z‖ ≤ C / Real.sqrt q.D ∧
      ∀ v : ℂ, v.re ≤ 0 →
        ‖q.tent B z * K P q u z - q.tent B v * K P q u v‖ ≤
          (C / Real.sqrt q.D) * q.L * ‖z-v‖ := by
  obtain ⟨C,hC,hc⟩ := K_regular P
  refine ⟨7*C,by positivity,fun q hq B hB u hu z hz => ?_⟩
  obtain ⟨h,h'⟩ := hc hq u hu z hz
  have t (v : ℂ) : ‖(q.tent B v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tent_mem _).1]
    exact (tent_mem _).2
  constructor
  · grw [norm_mul, t, one_mul, h]
    gcongr
    linarith
  · intro v hv
    grw [product_error, h, t, one_mul, h' v hv]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    grw [tent_diff hq hB]
    exact le_of_eq (by ring)


theorem kernelLaws : KernelLaws where
  exists_profile := profile_nonempty
  tent hq _ hB := ⟨taper_tent hq hB, tent_continuous⟩
  time P _ hq := ⟨psi_smooth P hq, psi_even P hq, psi_unit P hq, fun _ => psi_zero P hq⟩
  diagonal P _ hq := overlap_diag P hq
  decay P j := by
    obtain ⟨C, -, hc⟩ := overlap_decay P j
    exact ⟨C, fun _ hq u hu v _ => hc hq u hu v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
