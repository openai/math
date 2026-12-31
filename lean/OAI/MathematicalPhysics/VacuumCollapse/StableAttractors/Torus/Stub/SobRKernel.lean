module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RImpl.Average -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierMoment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import Mathlib.MeasureTheory.Group.Integral -- internal
import Mathlib.MeasureTheory.Measure.Haar.Unique -- internal
import Mathlib.Analysis.Calculus.Deriv.Inv -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus -- internal
import Mathlib.Data.Set.Finite.List -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Inward low passes and primitives

Definitions: `Basic`.

* Symbol of a single smooth averaging operator: derivatives bounded
  with rapid decay at the aperture scale (Fourier transform).
* Finite extrapolation therefore gives smooth low-pass multipliers
  with rapid decay and rapid accuracy on low frequencies
  (the latter by exact cancellation of a growing number of derivatives
  at zero and induction with the mean value theorem).
* Inward primitive of order -1: integrate a first derivative of the
  averaging symbol along a ray segment; use rapid decay.
* Cone sampling/locality on distributions via rolled kernels (also
  for the primitive by weak integration).
* Transfer of physical-space sup norm estimates from `Average`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub

set_option autoImplicit false

open scoped Price

open scoped ContDiff ComplexConjugate Accelerate FastAdditive

open MeasureTheory Set RImpl -- internal

variable {d : ℕ} (a : Stub d)

-- begin internal

section FT
variable {f : X d → ℂ}

theorem br_int (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (fun x => br x ^ n • f x) :=
  ((continuous_br.pow _).smul hf.continuous).integrable_of_hasCompactSupport hc.smul_left

theorem smooth_ft (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (ft f) :=
  contDiff_infty.mpr fun n => contDiff_ft (br_int hf hc n)

theorem decay_ft (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (w : List (Fin d)), w.length ≤ k →
      ∀ ξ, ‖pds w (ft f) ξ‖ ≤ C / br ξ ^ m := by
  let g (w : List (Fin d)) (x : X d) := pdsSymbol w (-x) * f x
  have hg w : ContDiff ℝ m (g w) :=
    ((contDiff_pdsSymbol w).comp contDiff_neg).mul
      (hf.of_le (WithTop.coe_le_coe.mpr le_top))
  choose C _ hC using fun w => norm_ft_decay_compact (hg w) hc.mul_left
  obtain ⟨B, hB, mass⟩ := finite_bound (List.finite_length_le (Fin d) k) C
  refine ⟨B, hB, fun w hw ξ => ?_⟩
  rw [pds_ft w (br_int hf hc _), div_eq_mul_inv]
  simp_rw [← pdsSymbol_neg]
  exact (hC w ξ).trans (mul_le_mul_of_nonneg_right (mass w hw)
    (inv_nonneg.mpr (pow_nonneg (br_pos ξ).le _)))
end FT

theorem all_at {f : X d → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ∞} {x} :
    CAt k f x :=
  (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

/-! ## Single bump symbol -/

def complexBump (d) (x : X d) : ℂ := bump d x

theorem cB_smooth (d) : ContDiff ℝ ∞ (complexBump d) :=
  Complex.ofRealCLM.contDiff.comp (bump_spec d).1

theorem cB_compact (d) : HasCompactSupport (complexBump d) := by
  refine .of_support_subset_isCompact (isCompact_closedBall 0 (1/2)) (fun x hx => ?_)
  exact (bump_spec d).2.1 (subset_tsupport _ (fun h => hx (by simp [complexBump, h])))

theorem base_translate :
    a.baseSym = fun ξ => wave a.v ξ * ft (complexBump d) (-a.r • ξ) := by
  funext ξ
  unfold baseSym ft
  rw [← integral_const_mul, ← rescale_integral a.pos a.v
    (fun y => wave a.v ξ * (_ * _))]
  apply integral_congr_ae
  filter_upwards with y
  unfold kernel complexBump
  rw [neg_smul, neg_neg, ← wave_smul, smul_inv_smul₀ a.pos.ne', wave_comm a.v ξ]
  have h : wave ξ y = wave ξ a.v * wave ξ (y - a.v) := by rw [← wave_add, add_sub_cancel]
  rw [Complex.ofReal_mul, h, Complex.real_smul]
  ring

theorem smooth_base : ContDiff ℝ ∞ a.baseSym := by
  rw [base_translate]
  exact (contDiff_wave_right a.v).mul ((smooth_ft (cB_smooth d) (cB_compact d)).comp
    (contDiff_id.const_smul _))

theorem base_decay (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (w : List (Fin d)), w.length ≤ k → ∀ ξ,
      ‖pds w a.baseSym ξ‖ ≤ C * a.size ^ w.length / br (a.r • ξ) ^ m := by
  obtain ⟨B, hB, bd⟩ := decay_ft (cB_smooth d) (cB_compact d) k m
  have sm := smooth_ft (cB_smooth d) (cB_compact d)
  refine ⟨2^k * B, mul_pos (by positivity) hB, fun a w hw ξ => ?_⟩
  rw [base_translate, mul_assoc, mul_div_assoc]
  apply norm_pds_smul_le (f := fun ξ => ft _ (-a.r • ξ)) w hw (all_at (contDiff_wave_right a.v))
    (all_at (sm.comp (contDiff_id.const_smul (-a.r))))
  intro u v huv
  have b := bd v (by omega) (-a.r • ξ)
  rw [neg_smul, br_neg] at b
  rw [pds_wave, norm_mul, norm_wave, one_mul, pds_comp_smul v (ft (complexBump d)),
    norm_smul, norm_pow, norm_neg, Real.norm_of_nonneg a.pos.le, neg_smul]
  rw [← huv, pow_add, mul_comm B, mul_div_assoc, mul_assoc]
  have hr := a.pos
  have hp := a.size_pos
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (norm_pdsSymbol ..).trans (pow_le_pow_left₀ (norm_nonneg _) a.norm_le_size _)
  · exact mul_le_mul (pow_le_pow_left₀ hr.le a.r_le_size _) b (norm_nonneg _) (by positivity)

/-! ## Low-pass symbols -/

theorem cancel_extr (f : X d → ℂ) (n : ℕ) (t : ℝ) (ξ : X d) :
    cancel f n (t • ξ) = extr n (fun s => f (s • ξ)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [cancel]
    rw [smul_smul, ih, ih, extr, frac, Complex.real_smul]
    have hn : (2 : ℂ) ^ (n+1) - 1 ≠ 0 := by
      exact_mod_cast (inv_pos.mp (frac_pos n)).ne'
    push_cast
    field_simp
    ring

theorem rad_pos (n : ℕ) : 0 < (2^n : ℝ)⁻¹ := by positivity

theorem times_rad {n} : times n (2^n)⁻¹ ⊆ Ioc (0 : ℝ) 1 :=
  fun _ h => ⟨(rad_pos n).trans_le h.1, h.2.trans (mul_inv_cancel₀ (by positivity)).le⟩

theorem sym_extr (n) :
    a.sym n = fun ξ => extr n (fun s => a.baseSym (s • ξ)) (2^n)⁻¹ :=
  funext (cancel_extr _ _ _)

theorem pds_sym (n) (w : List (Fin d)) (ξ) :
    pds w (a.sym n) ξ =
      extr n (fun s => s^w.length • pds w a.baseSym (s • ξ)) (2^n)⁻¹ := by
  rw [sym_extr, pds_extr (rad_pos n).le w (f := fun s y => a.baseSym (s • y))]
  · simp_rw [pds_comp_smul w a.baseSym]
  · exact fun s _ => all_at ((smooth_base a).comp (contDiff_id.const_smul s))

theorem br_scale {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ξ : X d) :
    r * br ξ ≤ br (r • ξ) := by
  rw [← brR_of_smul _ hr]
  exact brR_mono (by price) _

theorem br_step {s r : ℝ} (hr : 0 < r) (hs : r ≤ s) (ξ : X d) :
    br (r • ξ) ≤ br (s • ξ) := by
  have sp := hr.trans_le hs
  have h := br_smul_le (r/s) (s • ξ)
  rwa [smul_smul, div_mul_cancel₀ _ sp.ne', max_eq_left (by price), one_mul] at h

theorem base_zero : a.baseSym 0 = 1 := by
  simp [baseSym, wave_zero_left, integral_complex_ofReal, kernel_mass]

-- end internal

public theorem smooth_sym (n : ℕ) : ContDiff ℝ ∞ (a.sym n) := /-impl-/ by
  rw [sym_extr]
  exact contDiff_iff_contDiffAt.mpr fun _ => extr_reg (rad_pos n).le
    (fun s _ => all_at ((smooth_base a).comp (contDiff_id.const_smul s)))

/-- Schwartz estimates at the scale 2^n, with costs in inverse aperture.
Rescale frequency derivatives in each sample, then use rapid concentration
of the extrapolation on the smallest scales (`extr_growth`). -/
public theorem sym_decay (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)) (_ : w.length ≤ k)
      (ξ : X d), ‖pds w (a.sym n) ξ‖ ≤
        C / a.r ^ m * ((2^n)⁻¹) ^ w.length / br ((2^n : ℝ)⁻¹ • ξ) ^ m := /-impl-/ by
  obtain ⟨C, hC, bd⟩ := base_decay d k m
  refine ⟨mass k * C, mul_pos (mass_pos _) hC, fun a n w hw ξ => ?_⟩
  have hr := rad_pos n
  have hp := a.pos
  rw [pds_sym]
  refine (extr_growth (B := C / (a.r * br ((2^n : ℝ)⁻¹ • ξ))^m) w.length hr.le ?_).trans ?_
  · intro s hs
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr.le.trans hs.1) _), mul_comm _ (s^_)]
    refine mul_le_mul_of_nonneg_left ((bd a w hw _).trans ?_) (pow_nonneg (hr.le.trans hs.1) _)
    have hsize : a.size ≤ 1 := a.small
    refine div_le_div₀ hC.le
      (mul_le_of_le_one_right hC.le (pow_le_one₀ a.size_pos.le hsize)) (by positivity)
      (pow_le_pow_left₀ (by positivity) ?_ _)
    exact (mul_le_mul_of_nonneg_left (br_step hr hs.1 ξ) hp.le).trans
      (br_scale hp.le (a.r_le_size.trans hsize) _)
  · refine (mul_le_mul_of_nonneg_right (mass_mono hw) (by positivity)).trans ?_
    rw [mul_pow, div_mul_eq_div_div]
    exact le_of_eq (by ring)

@[simp] public theorem sym_zero (n : ℕ) : a.sym n 0 = 1 := /-impl-/ by
  simp [sym_extr, base_zero, extr_const]

public theorem sym_neg (n : ℕ) (ξ : X d) : a.sym n (-ξ) = conj (a.sym n ξ) := /-impl-/ by
  have b η : a.baseSym (-η) = conj (a.baseSym η) := by
    simp [baseSym, ← integral_conj, conj_wave]
  simp_rw [sym_extr, smul_neg, b]
  exact extr_clm n Complex.conjCLE.toContinuousLinearMap (fun s => a.baseSym (s • ξ)) _

-- begin internal

theorem flat {n} {w : List (Fin d)} (h : w.length ≤ n) :
    pds w (fun ξ => a.sym n ξ - 1) 0 = 0 := by
  by_cases hw : w = []
  · simp [hw, sym_zero]
  rw [pds_sub w (all_at (smooth_sym a n)) (all_at contDiff_const),
    pds_const_of_ne_nil w hw, sub_zero, pds_sym]
  simp_rw [smul_zero]
  exact extr_pow (List.length_pos_iff.mpr hw) h _ _

theorem radial {f : X d → ℂ} {B R : ℝ} (hf : Differentiable ℝ f) (hz : f 0 = 0)
    (hb : 0 ≤ B) (h : ∀ i y, ‖y‖ ≤ R → ‖pd i f y‖ ≤ B) {ξ} (hx : ‖ξ‖ ≤ R) :
    ‖f ξ‖ ≤ d * B * R := by
  have ⟨h0, hx'⟩ : (0 : X d) ∈ Metric.closedBall 0 R ∧ ξ ∈ Metric.closedBall 0 R := by
    simp [hx, (norm_nonneg _).trans hx]
  rw [← sub_zero (f ξ), ← hz]
  refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (C := d*B) (fun x _ => hf x) ?_ h0 hx').trans
      (mul_le_mul_of_nonneg_left (by simpa using hx) (by positivity))
  intro y hy
  simpa only [Fintype.card_fin] using norm_fderiv_le_of_pd (fun i => h i y (by simpa using hy))

/-- On the ball of radius R ≥ 1. Induct on m, gaining R/2^n each step
by radial integration. For n too small to use flatness,
this ratio is already bounded below in terms of k. -/
theorem error_bound (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)), w.length ≤ k →
      ∀ (R : ℝ), 1 ≤ R → ∀ ξ, ‖ξ‖ ≤ R →
        ‖pds w (fun η => a.sym n η - 1) ξ‖ ≤ C * (2^n)⁻¹ ^ w.length * (R * (2^n)⁻¹)^m := by
  induction m generalizing k with
  | zero =>
    obtain ⟨C, hC, bd⟩ := sym_decay d k 0
    refine ⟨C+1, by positivity, fun a n w hw R _ ξ _ => ?_⟩
    rw [pow_zero, mul_one, add_mul, pds_sub w (all_at (smooth_sym a n)) (all_at contDiff_const)]
    refine (norm_sub_le ..).trans (add_le_add (by simpa using bd a n w hw ξ) ?_)
    by_cases h : w = []
    · simp [h]
    rw [pds_const_of_ne_nil w h, norm_zero]
    positivity
  | succ m ih =>
    obtain ⟨C, hC, bd⟩ := ih (k+1)
    refine ⟨(d+2^k) * C, by positivity, fun a n w hw R hR ξ hx => ?_⟩
    have rh : 0 < R := by price only [hR]
    rw [pow_succ]
    by_cases h : w.length ≤ n
    · have f := (smooth_sym a n).sub (contDiff_const (c := (1 : ℂ)))
      refine (radial (fun x => ((all_at (k := ⊤) (x := x) f).pds w (l := 1) le_top).diff le_rfl)
        (flat a h) (B := C * (2^n)⁻¹^(w.length + 1) * (R * (2^n)⁻¹)^m) (by positivity)
        (fun i => bd a n (i :: w) (Nat.succ_le_succ hw) R hR) hx).trans ?_
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (show (0 : ℝ) ≤ 2^k by positivity)) (by positivity)) rh.le).trans ?_
      price only
    · refine (bd a n w (by omega) R hR ξ hx).trans ?_
      have s : 1 ≤ (d+2^k) * (R * (2^n)⁻¹) := by
        have : (2 : ℝ)^n ≤ d+2^k := (pow_le_pow_right₀ (by norm_num) (show n ≤ k by omega)).trans
          (le_add_of_nonneg_left (by positivity))
        rw [← mul_assoc, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact this.trans (le_mul_of_one_le_right (by positivity) hR)
      exact (le_mul_of_one_le_left (by positivity) s).trans (by price only)

-- end internal

/-- All-orders approximation at low frequencies. -/
public theorem sym_error (d k m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (w : List (Fin d)) (_ : w.length ≤ k)
      (ξ : X d), ‖pds w (fun ξ => a.sym n ξ - 1) ξ‖ ≤
        C * ((2^n)⁻¹) ^ w.length * (br ξ / 2^n) ^ m := /-impl-/ by
  obtain ⟨C, hC, b⟩ := error_bound d k m
  refine ⟨C, hC, fun a n w hw ξ => ?_⟩
  rw [div_eq_mul_inv]
  exact b a n w hw _ (one_le_br ξ) ξ (norm_le_br ξ)

/-! ## Primitive symbols -/

section Primitive
variable (i : Fin d)

-- begin internal

/-- Sample symbol with −yᵢ inserted; I times the derivative. -/
def moment (ξ : X d) : ℂ :=
  ∫ y, ((-(a.kernel y * y i) : ℝ) : ℂ) * wave ξ y

theorem prim_moment (ξ) :
    a.primSym i ξ = ∫ t in Ioc (0 : ℝ) 1, moment a i (t • ξ) := by
  simp [primSym, moment, integral_neg]

theorem norm_moment (ξ) : ‖moment a i ξ‖ ≤ a.size := by
  unfold moment
  simp_rw [← mul_neg, Complex.ofReal_mul, mul_assoc, ← Complex.real_smul]
  refine weighted_bound a (fun y hy => ?_)
  rw [norm_smul, norm_wave, mul_one, norm_neg]
  exact (norm_le_pi_norm y i).trans (disk_bound a hy)

theorem moment_pd :
    moment a i = fun ξ => Complex.I * pd i a.baseSym ξ := by
  let f (x) := (a.kernel x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (kernel_smooth a)
  have hc : HasCompactSupport f := (kernel_compact a).comp_left (g := Complex.ofReal) rfl
  have eq : a.baseSym = fun ξ => ft f ((-1 : ℝ) • ξ) := by funext y; simp [baseSym, ft, f, mul_comm]
  funext ξ
  have pd_eq : pd i a.baseSym ξ = -pd i (ft f) (-ξ) := by
    rw [eq, pd_comp_smul]
    simp
  rw [pd_eq, pd_ft _ (by simpa using br_int hf hc 1), mul_neg, ← neg_mul]
  unfold moment ft
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [neg_neg, Complex.ofReal_neg, Complex.ofReal_mul]
  dsimp [f]
  linear_combination -(wave ξ y * (y i) * a.kernel y : ℂ) * Complex.I_sq

theorem smooth_base_pd : ContDiff ℝ ∞ (pd i a.baseSym) :=
  contDiff_iff_contDiffAt.mpr fun x => (all_at (k := ⊤) (x := x) (smooth_base a)).pd i le_top

theorem smooth_moment : ContDiff ℝ ∞ (moment a i) := by
  rw [moment_pd]
  exact contDiff_const.mul (smooth_base_pd a i)

theorem norm_pds_moment (w : List (Fin d)) (ξ) :
    ‖pds w (moment a i) ξ‖ = ‖pds (w ++ [i]) a.baseSym ξ‖ := by
  have h : pds w (moment a i) ξ = Complex.I * pds w (pd i a.baseSym) ξ := by
    rw [moment_pd]
    exact pds_clm (ContinuousLinearMap.mul ℝ ℂ Complex.I) w (all_at (smooth_base_pd a i))
  rw [h, norm_mul, Complex.norm_I, one_mul, pds_append]
  rfl

theorem prim_jet (ξ) :
    IntJet ⊤ (volume.restrict (Ioc (0 : ℝ) 1)) (fun η t => moment a i (t • η)) ξ :=
  intJet_compact_measure (s := Icc 0 1) isCompact_Icc
    ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h))
    (fun _ _ => ((smooth_moment a i).comp (contDiff_snd.smul contDiff_fst)).contDiffAt)

theorem int_tail {f : ℝ → ℂ} {C r : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ C / (1+t*r)^2) :
    ‖∫ t in Ioc (0 : ℝ) 1, f t‖ ≤ C / r := by
  have hp (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : 1 + t*r ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at ht
    have := ht.1
    positivity
  have hi : IntervalIntegrable (fun t => C / (1+t*r)^2) volume 0 1 :=
    (continuousOn_const.div
      (((continuous_const.add (continuous_id.mul continuous_const)).pow 2).continuousOn)
      (fun t ht => pow_ne_zero _ (hp t ht))).intervalIntegrable
  have hd t (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => C*t/(1+t*r)) (C / (1+t*r)^2) t := by
    refine (((hasDerivAt_id' t).const_mul _).div (((hasDerivAt_id' t).mul_const _).const_add _)
      (hp t ht)).congr_deriv ?_
    ring
  refine (norm_integral_le_of_norm_le hi.1 ((ae_restrict_mem measurableSet_Ioc).mono h)).trans ?_
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mul_zero, zero_div, sub_zero, mul_one, one_mul]
  exact div_le_div_of_nonneg_left hc hr (by simp)

theorem cut_tail {r B t C : ℝ} (hr : 0 < r) (hb : 1 ≤ B) (ht : 0 ≤ t)
    (h : t*r ≤ B) (hc : 0 ≤ C) {l k : ℕ} (hl : l ≤ k) :
    t^l * (C / B^(k+2)) ≤ 4 * C / r^l / (1+t*r)^2 := by
  have h₂ : (1+t*r)^2 ≤ 4*B^2 := by price only [hb, h, ht, hr]
  have h₁ : t^l * r^l ≤ B^k := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ hb hl)
  have := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
    (pow_nonneg (zero_le_one.trans hb) _)) hc
  rw [← mul_div_assoc, ← div_mul_eq_div_div,
    div_le_div_iff₀ (pow_pos (zero_lt_one.trans_le hb) _) (by positivity), pow_add]
  price only [this]

-- end internal

public theorem norm_primSym_le (ξ : X d) : ‖a.primSym i ξ‖ ≤ a.size := /-impl-/ by
  rw [prim_moment]
  refine (norm_setIntegral_le_of_norm_le_const (by simp)
    (fun t _ => norm_moment a i _)).trans ?_
  simp

public theorem primSym_neg (ξ : X d) : a.primSym i (-ξ) = conj (a.primSym i ξ) := /-impl-/ by
  simp [primSym, ← integral_conj, conj_wave]

public theorem smooth_primSym : ContDiff ℝ ∞ (a.primSym i) := /-impl-/ by
  rw [funext (prim_moment a i)]
  exact contDiff_iff_contDiffAt.mpr fun ξ => (prim_jet a i ξ).reg

public theorem primSym_div (ξ : X d) :
    ∑ i, Complex.I * ξ i * a.primSym i ξ = 1 - a.sym 0 ξ := /-impl-/ by
  let g i (t : ℝ) := Complex.I * ξ i * moment a i (t • ξ)
  have cg i : Continuous (g i) := continuous_const.mul ((smooth_moment a i).continuous.comp
    (continuous_id.smul continuous_const))
  have hd t : HasDerivAt (fun t : ℝ => -a.baseSym (t • ξ)) (∑ i, g i t) t := by
    have ht : HasDerivAt (fun t : ℝ => t • ξ) ξ t := by
      simpa using (hasDerivAt_id' t).smul_const ξ
    refine (((smooth_base a).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht).neg.congr_deriv ?_
    rw [fderiv_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change -(ξ i • _) = Complex.I * ξ i * _
    rw [Complex.real_smul, moment_pd, mul_right_comm Complex.I, ← mul_assoc Complex.I Complex.I,
      Complex.I_mul_I, neg_one_mul, neg_mul, mul_comm]
  simp_rw [prim_moment, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (f := g) (fun i _ => (cg i).intervalIntegrable ..),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_finsetSum _ (fun i _ => cg i)).intervalIntegrable ..)]
  simp [base_zero, sym, cancel, sub_eq_add_neg, add_comm]

/-- Order −1 estimates. Integration along rays gains an inverse bracket
(`int_tail`); each derivative gains another as it brings down t
(`cut_tail`). -/
public theorem primSym_decay (d k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (i : Fin d) (w : List (Fin d)) (_ : w.length ≤ k)
      (ξ : X d), ‖pds w (a.primSym i) ξ‖ ≤
        C * ((a.size / a.r) / br ξ) ^ (w.length + 1) := /-impl-/ by
  obtain ⟨C, hC, bd⟩ := base_decay d (k+1) (k+2)
  refine ⟨4*C, by positivity, fun a i w hw ξ => ?_⟩
  have hp := a.size_pos
  have hr := mul_pos a.pos (br_pos ξ)
  rw [funext (prim_moment a i), (prim_jet a i ξ).pds w le_top]
  refine (int_tail (C := 4 * (C * a.size^(w.length+1)) / (a.r * br ξ)^w.length) (by positivity)
    hr ?_).trans ?_
  · intro t ht
    have htn := pow_nonneg ht.1.le w.length
    rw [pds_comp_smul w (moment a i), norm_smul, Real.norm_of_nonneg htn, norm_pds_moment]
    refine (mul_le_mul_of_nonneg_left (bd a _ (by simpa) _) htn).trans ?_
    rw [List.length_append, List.length_singleton]
    refine cut_tail hr (one_le_br _) ht.1.le ?_ (by positivity) hw
    rw [← mul_assoc, mul_comm t, smul_smul]
    exact br_scale (mul_nonneg a.pos.le ht.1.le)
      ((mul_le_of_le_one_left ht.1.le (a.r_le_size.trans a.small)).trans ht.2) ξ
  · rw [← div_mul_eq_div_div, ← pow_succ, ← div_mul_eq_div_div, div_pow]
    exact le_of_eq (by ring)

end Primitive

/-!
## Packet operators

The packet `g` is supported on the far disk of the stub. A positive
dilation t gives a test function on the torus by rolling. We deduce
smoothness, locality and integral formulas.
-/

-- begin internal

structure Packet (g s : X d → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ g
  supp : Function.support g ⊆ disk a
  symbol (ξ) : s ξ = ∫ y, g y * wave ξ y

/-- Test before rolling: after rescaling (for t > 0) and reflection (to sample at x via
convolution). Rolls to a test with Fourier coefficients s(t k). -/
def emit (g : X d → ℂ) (t : ℝ) (y : X d) : ℂ :=
  (cvol d)⁻¹ • (t^d)⁻¹ • g (t⁻¹ • -y)

/-- Read the signal on a torus distribution. -/
def listen (s : X d → ℂ) (t : ℝ) (u : D d) : D d :=
  fun k => s (t • lat k) * u k

theorem emit_integral (g : X d → ℂ) {t : ℝ} (ht : 0 < t) (f : X d → ℂ) :
    cvol d • (∫ y, f y * emit g t y) = ∫ y, g y * f (-(t • y)) := by
  rw [← integral_smul, ← integral_neg_eq_self,
    ← rescale_integral ht (0 : X d) (fun y => g y * f (-(t • y)))]
  apply integral_congr_ae
  filter_upwards with y
  rw [emit, neg_neg, sub_zero, smul_inv_smul₀ ht.ne', mul_smul_comm,
    smul_inv_smul₀ (cvol_pos d).ne', mul_smul_comm, mul_comm (f _)]

namespace Packet

variable {a} {g s : X d → ℂ} {t : ℝ} (h : Packet a g s)
include h

theorem reg (t) : ContDiff ℝ ∞ (emit g t) :=
  ((h.smooth.comp (contDiff_neg.const_smul _)).const_smul _).const_smul _

theorem locus (ht : 0 < t) :
    tsupport (emit g t) ⊆ (fun z => -(t • z)) '' disk a := by
  refine closure_minimal ?_ ((disk_compact a).image (by fun_prop)).isClosed
  intro y hy
  refine ⟨t⁻¹ • -y, h.supp (fun he => hy ?_), ?_⟩
  · rw [emit, he, smul_zero, smul_zero]
  · simp [smul_inv_smul₀ ht.ne']

theorem compact (ht : 0 < t) : HasCompactSupport (emit g t) :=
  ((disk_compact a).image (by fun_prop)).of_isClosed_subset (isClosed_tsupport _) (h.locus ht)

theorem listen_eq (ht : 0 < t) (u) :
    listen s t u = u * fc (roll (emit g t)) := by
  funext k
  rw [listen, Pi.mul_apply, fc_roll ((h.reg _).continuous.integrable_of_hasCompactSupport
      (h.compact ht)), ft, emit_integral _ ht (wave _), h.symbol, mul_comm]
  simp_rw [wave_neg, neg_neg, wave_smul]

theorem fast (ht : 0 < t) {u} (hu : Slow u) :
    Fast (listen s t u) := by
  rw [h.listen_eq ht, mul_comm]
  exact (test_roll (h.compact ht) (h.reg _)).fast.mul hu

theorem loc (ht : 0 < t)
    {u v : D d} {A} (he : EqIn u v A)
    (x) (hx : ∀ z ∈ disk a, x + t • z ∈ cell A) :
    syn (listen s t u) x = syn (listen s t v) x := by
  rw [h.listen_eq ht, h.listen_eq ht]
  refine he.conv_roll (h.reg _) (h.compact ht) x (fun y hy => ?_)
  obtain ⟨z, hz, rfl⟩ := h.locus ht hy
  simpa using hx z hz

theorem listen_fc (ht : 0 < t)
    {f : X d → ℂ} (pf : Per f) (hf : Integrable f (μ d)) (x) :
    syn (listen s t (fc f)) x = ∫ y, g y * f (x + t • y) := by
  rw [h.listen_eq ht, syn_conv_roll pf hf (h.reg _) (h.compact ht),
    emit_integral _ ht (fun y => f (x-y))]
  simp

end Packet

/-! ## Low-pass operator -/

theorem kernel_pkt : Packet a (fun y => a.kernel y) a.baseSym where
  symbol _ := rfl
  smooth := Complex.ofRealCLM.contDiff.comp (kernel_smooth a)
  supp := fun _ hy => kernel_support a (fun h => hy (by simp [h]))

def extrD (n : ℕ) (f : ℝ → D d) (t : ℝ) : D d :=
  fun k => extr n (fun s => f s k) t

theorem extrD_spec (n) {f : ℝ → D d} (hf : ∀ s, 0 < s → Fast (f s))
    {t} (ht : 0 < t) :
    Fast (extrD n f t) ∧ ∀ x, syn (extrD n f t) x = extr n (fun s => syn (f s) x) t := by
  induction n generalizing t with
  | zero => exact ⟨hf t ht, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h, hx⟩ := ih ht
    obtain ⟨g, gx⟩ := ih (mul_pos (by norm_num : (0 : ℝ)<2) ht)
    rw [show extrD (n+1) f t = extrD n f t + frac n • (extrD n f t - extrD n f (2*t)) from rfl]
    have k := (h.sub g).smul (frac n)
    rw [syn_add h.summable k.summable, syn_smul, syn_sub h.summable g.summable]
    exact ⟨h.add k, fun x => by rw [extr, ← hx, ← gx]; rfl⟩

/-- The low pass is extrapolation of the scaled packet readings. -/
theorem low_spec (n) {u} (hu : Slow u) :
    Fast (a.low n u) ∧ ∀ x, syn (a.low n u) x =
      extr n (fun s => syn (listen a.baseSym s u) x) (2^n)⁻¹ := by
  have eq : a.low n u = extrD n (fun s => listen a.baseSym s u) (2^n)⁻¹ := by
    funext k
    unfold low
    rw [sym_extr]
    exact (extr_clm n ((ContinuousLinearMap.mul ℝ ℂ).flip (u k))
      (fun s => a.baseSym (s • lat k)) _).symm
  rw [eq]
  exact extrD_spec n (fun _ hs => (kernel_pkt a).fast hs hu) (rad_pos n)

theorem low_fc (n) {f : X d → ℂ} (pf : Per f) (hf : Integrable f (μ d)) :
    syn (a.low n (fc f)) = avg a n (2^n)⁻¹ f := by
  funext x
  rw [(low_spec a n (slow_fc _)).2, avg]
  refine extr_congr (rad_pos n).le fun t ht => ?_
  rw [(kernel_pkt a).listen_fc (times_rad ht).1 pf hf, sample]
  simp [Complex.real_smul]

-- end internal

public theorem fast_low (n : ℕ) {u : D d} (hu : Slow u) : Fast (a.low n u) := /-impl-/
  (low_spec a n hu).1

/-- Value depends only on input on the sampled cone. -/
public theorem low_local (n : ℕ) {u v : D d} (hu : Slow u) (hv : Slow v)
    {s} (h : EqIn u v s) (x : X d) (hx : ∀ z ∈ a.shifts, x + z ∈ cell s) :
    syn (a.low n u) x = syn (a.low n v) x := /-impl-/ by
  rw [(low_spec a n hu).2, (low_spec a n hv).2]
  exact extr_congr (rad_pos n).le fun t ht =>
    (kernel_pkt a).loc (times_rad ht).1 h x
      fun z hz => hx _ ⟨t, times_rad ht, z, (disk_dist a hz).le, rfl⟩

/-- At n=0, only the far end is sampled. -/
public theorem low_zero_local {u v : D d} (hu : Slow u) (hv : Slow v)
    {s} (h : EqIn u v s) (x : X d) (hx : ∀ z, dist z a.v ≤ a.r → x + z ∈ cell s) :
    syn (a.low 0 u) x = syn (a.low 0 v) x := /-impl-/ by
  rw [(low_spec a 0 hu).2, (low_spec a 0 hv).2, extr, extr]
  exact (kernel_pkt a).loc (rad_pos 0) h x
    fun z hz => by simpa using hx z (disk_dist a hz).le

public theorem conjD_low (n : ℕ) (u : D d) : conjD (a.low n u) = a.low n (conjD u) := /-impl-/ by
  funext k
  simp [conjD, low, lat_neg, sym_neg]

/-- C^k cost of raising regularity from r via Low. -/
public theorem low_cb (d r k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (u : D d) (B : ℝ),
      CBdD r u B → CBdD k (a.low n u) (C * (2^n / a.r)^(k-r) * B) := /-impl-/ by
  obtain ⟨C, hC, bd⟩ := avg_cb (F := ℂ) d r k
  refine ⟨C, hC, ?_⟩
  rintro a n u B ⟨f, pf, hf, rfl⟩
  refine ⟨_, per_syn _, ?_, (fast_low a n (slow_fc f)).fc_syn⟩
  rw [low_fc _ _ pf (integrable_μ hf.continuous)]
  exact bd a n f B hf

/-- C^k approximation rate. -/
public theorem low_cb_error (d r k : ℕ) (hk : k ≤ r) :
    ∃ C > (0 : ℝ), ∀ (a : Stub d) (n : ℕ) (u : D d) (B : ℝ),
      CBdD r u B → CBdD k (u - a.low n u) (C * ((2^n)⁻¹)^(r-k) * B) := /-impl-/ by
  obtain ⟨C, hC, bd⟩ := avg_cb_error (F := ℂ) d r k hk
  refine ⟨C, hC, ?_⟩
  rintro a n u B ⟨f, pf, hf, rfl⟩
  have h := fast_low a n (slow_fc f)
  have hi := integrable_μ hf.continuous
  refine ⟨_, pf.sub (per_syn (a.low n (fc f))), ?_, ?_⟩
  · rw [low_fc _ _ pf hi]
    exact bd a n f B hf
  · exact (fc_sub hi (integrable_μ (continuous_syn h.summable))).trans (congrArg _ h.fc_syn)

/-! ## Primitive operator -/

section PrimitiveOp

public theorem prim_div (u : D d) : ∑ i, dp i (a.prim i u) = u - a.low 0 u := /-impl-/ by
  funext k
  simp only [Finset.sum_apply, dp, prim, Pi.sub_apply, low, ← mul_assoc, ← Finset.sum_mul]
  have h := primSym_div a (lat k)
  simp only [lat, Complex.ofReal_intCast] at h
  rw [h, sub_mul, one_mul]

variable (i : Fin d)

public theorem conjD_prim (u : D d) : conjD (a.prim i u) = a.prim i (conjD u) := /-impl-/ by
  funext k
  simp [conjD, prim, lat_neg, primSym_neg]

public theorem slow_prim {u : D d} (hu : Slow u) : Slow (a.prim i u) := /-impl-/ by
  refine hu.mono fun k => ?_
  rw [prim, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((norm_primSym_le ..).trans a.small)

-- begin internal

theorem pair_prim {u w} (hu : Slow u) (hw : Fast w) :
    pair (a.prim i u) w = ∫ t in Ioc (0 : ℝ) 1, pair (listen (moment a i) t u) w := by
  unfold pair prim
  simp_rw [prim_moment, ← integral_mul_const]
  have cont k : Continuous (fun t => listen (moment a i) t u k * w (-k)) :=
    (((smooth_moment a i).continuous.comp (continuous_id.smul continuous_const)).mul
      continuous_const).mul continuous_const
  refine integral_tsum_of_summable_integral_norm
    (fun k => (cont k).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    (fun k => ?_) (hw.reflect.mul hu).summable.norm
  simp only [Pi.mul_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖w (-k) * u k‖)
    (f := fun t => ‖listen (moment a i) t u k * w (-k)‖)
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) ?_).trans ?_ |>.trans' (le_abs_self _)
  · filter_upwards with t
    rw [norm_norm, listen, mul_assoc, mul_comm (w _), norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_moment ..).trans a.small)
  · simp [Measure.real]

-- end internal

/-- The primitive samples locally in the cone (for each disk reading,
then by weak integration). -/
public theorem prim_local {u v : D d} (hu : Slow u) (hv : Slow v)
    {s t} (h : EqIn u v s) (ht : ∀ x ∈ cell t, ∀ z ∈ a.shifts, x + z ∈ cell s) :
    EqIn (a.prim i u) (a.prim i v) t := /-impl-/ by
  let g y := ((-(a.kernel y * y i) : ℝ) : ℂ)
  have pkt : Packet a g (moment a i) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp (((kernel_smooth a).mul
      (contDiff_apply ℝ ℝ i)).neg), fun y hy => kernel_support a (fun e => hy ?_), fun _ => rfl⟩
    simp [g, e]
  intro f hf hs
  rw [pair_prim a i hu hf.fast, pair_prim a i hv hf.fast]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  refine ((eqIn_syn_iff (s := t) (pkt.fast hr.1 hu).summable
    (pkt.fast hr.1 hv).summable).mpr ?_) f hf hs
  exact fun x hx => pkt.loc hr.1 h x fun z hz =>
    ht x (interior_subset_cell _ hx) _ ⟨r, hr, z, (disk_dist a hz).le, rfl⟩

end PrimitiveOp

/-! ## Elementary algebra -/

section
variable (n : ℕ)

public theorem low_zero : a.low n 0 = 0 :=
  funext fun _ => mul_zero _

public theorem low_add (u v : D d) : a.low n (u+v) = a.low n u + a.low n v :=
  funext fun _ => mul_add ..

public theorem low_sub (u v : D d) : a.low n (u-v) = a.low n u - a.low n v :=
  funext fun _ => mul_sub ..

public theorem low_smul (z : ℂ) (u : D d) : a.low n (z • u) = z • a.low n u :=
  funext fun _ => mul_left_comm ..

public theorem dp_low (j : Fin d) (u : D d) : dp j (a.low n u) = a.low n (dp j u) :=
  funext fun _ => mul_left_comm ..

end

section
variable (i : Fin d)

public theorem prim_zero : a.prim i 0 = 0 :=
  funext fun _ => mul_zero _

public theorem prim_add (u v : D d) : a.prim i (u+v) = a.prim i u + a.prim i v :=
  funext fun _ => mul_add ..

public theorem prim_sub (u v : D d) : a.prim i (u-v) = a.prim i u - a.prim i v :=
  funext fun _ => mul_sub ..

public theorem prim_smul (z : ℂ) (u : D d) : a.prim i (z • u) = z • a.prim i u :=
  funext fun _ => mul_left_comm ..

public theorem dp_prim (j : Fin d) (u : D d) : dp j (a.prim i u) = a.prim i (dp j u) :=
  funext fun _ => mul_left_comm ..

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Stub
