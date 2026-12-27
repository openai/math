module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

variable {m d h D : ℝ} {f : ℝ → ℂ}

private def w (m d x : ℝ) := 1 + ((x-m)/d)^2

private lemma w_pos : 0 < w m d h := by unfold w; positivity

private lemma w_le (hd : 0 < d) {x y : ℝ} (h : |x-y| ≤ d) : w m d x ≤ 3 * w m d y := by
  have h₁ : -1 ≤ (x-m)/d - (y-m)/d := by
    rw [← sub_div, le_div_iff₀ hd]; linarith [(abs_le.mp h).1]
  have h₂ : (x-m)/d - (y-m)/d ≤ 1 := by
    rw [← sub_div, div_le_iff₀ hd]; linarith [(abs_le.mp h).2]
  unfold w
  generalize (x-m)/d = a, (y-m)/d = b at *
  nlinarith [sq_nonneg (a-2*b)]

private lemma w_integral (m : ℝ) (hd : 0 < d) :
    ∫ x, (w m d x)⁻¹ = d * π := by
  unfold w
  rw [integral_sub_right_eq_self (fun x => (1 + (x/d)^2)⁻¹),
    Measure.integral_comp_div (fun x => (1+x^2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos hd, smul_eq_mul]

variable {k : ℕ} {a : Fin k → ℝ}

private lemma w_sum (m : ℝ) (hh : 0 < h) (hd : h ≤ d) (ha : Apart a (fun i => a i + h)) :
    ∑ i, (w m d (a i))⁻¹ ≤ 12 * (d/h) := by
  have hd' := hh.trans_le hd
  have hi : Integrable (fun x => (w m d x)⁻¹) := by
    by_contra hn
    have hz := integral_undef hn
    rw [w_integral m hd'] at hz
    exact (by positivity : d*π ≠ 0) hz
  rw [← mul_div_assoc, le_div_iff₀ hh, Finset.sum_mul]
  calc
    _ ≤ 3 * ∑ i, ∫ x in Ioc (a i) (a i + h), (w m d x)⁻¹ := ?_
    _ ≤ 3 * ∫ x, (w m d x)⁻¹ := by
        gcongr
        exact ha.sum_integral_le hi (fun x => inv_nonneg.mpr w_pos.le)
    _ ≤ _ := by rw [w_integral m hd']; nlinarith [pi_le_four]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (w m d (a i))⁻¹ * h = ∫ _x in Ioc (a i) (a i + h), (w m d (a i))⁻¹ := by
    rw [setIntegral_const, volume_real_Ioc, smul_eq_mul]
    simp [hh.le, mul_comm]
  rw [he, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_const _) ((hi.const_mul _).integrableOn)
    measurableSet_Ioc ?_
  rintro x ⟨hl, hu⟩
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ w_pos w_pos, one_mul]
  exact w_le hd' (by rw [abs_le]; constructor <;> linarith)

private lemma sq_int (hf : Short f) (m : ℝ) :
    Integrable (fun x => ‖f x‖^2 * (x-m)^2) := by
  have hh := l2_integrable (hf.mul (g := fun x => ((x-m:ℝ):ℂ)) (by fun_prop)).mem
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using hh

private lemma w_budget (hf : Short f) (hd : 0 < d)
    (hb : ∫ x, ‖f x‖^2 * (x-m)^2 ≤ d^2 * l2 f ^ 2) :
    Integrable (fun x => w m d x * ‖f x‖^2) ∧
    ∫ x, w m d x * ‖f x‖^2 ≤ 2 * l2 f ^ 2 := by
  have hi := (sq_int hf m).div_const (d^2)
  have he (x : ℝ) : w m d x * ‖f x‖^2 = ‖f x‖^2 + ‖f x‖^2 * (x-m)^2 / d^2 := by
    rw [w]; ring
  simp_rw [he]
  refine ⟨(l2_integrable hf.mem).add hi, ?_⟩
  rw [integral_add (l2_integrable hf.mem) hi, ← l2_sq, integral_div, two_mul]
  gcongr
  rwa [div_le_iff₀ (by positivity), mul_comm]

private lemma w_mass (hf : Short f) (hh : 0 < h) (hd : h ≤ d)
    (hb : ∫ x, ‖f x‖^2 * (x-m)^2 ≤ d^2 * l2 f ^ 2)
    (ha : Apart a (fun i => a i + h)) :
    ∑ i, w m d (a i) * l2 f (volume.restrict (Ioc (a i) (a i + h))) ^ 2 ≤
      6 * l2 f ^ 2 := by
  obtain ⟨hi, hi'⟩ := w_budget hf (hh.trans_le hd) hb
  calc
    _ ≤ 3 * ∑ i, ∫ x in Ioc (a i) (a i + h), w m d x * ‖f x‖^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [l2_sq, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (((l2_integrable hf.mem).const_mul _).integrableOn)
        ((hi.const_mul _).integrableOn) measurableSet_Ioc ?_
      rintro x ⟨hl, hu⟩
      rw [← mul_assoc]
      gcongr
      exact w_le (hh.trans_le hd) (by rw [abs_le]; constructor <;> linarith)
    _ ≤ 3 * (2 * l2 f ^ 2) := by
      gcongr
      exact (ha.sum_integral_le hi (fun _ => mul_nonneg w_pos.le (sq_nonneg _))).trans hi'
    _ = _ := by ring

lemma Packs.of_center (hf : Short f) (hh : 0 < h) (hD : 0 ≤ D)
    (hb : ∫ x, ‖f x‖^2 * (x-m)^2 ≤ D^2 * l2 f ^ 2) :
    Packs f h (10 * √(1+D/h) * l2 f) := by
  intro k a ha
  let d := h + D
  have hd : h ≤ d := by unfold d; linarith
  let u := fun i => w m d (a i)
  have hu (i) : 0 < u i := w_pos
  let z := fun i => l2 f (volume.restrict (Ioc (a i) (a i + h)))
  have hsum : (∑ i, z i)^2 ≤
      (∑ i, (u i)⁻¹) * (∑ i, u i * z i ^ 2) := by
    have h₀ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => (√(u i))⁻¹) (fun i => √(u i) * z i)
    have hn (i) : √(u i) ≠ 0 := (sqrt_pos.mpr (hu i)).ne'
    simpa only [inv_mul_cancel_left₀ (hn _), inv_pow, mul_pow,
      sq_sqrt (le_of_lt (hu _))] using h₀
  have hl : 0 ≤ l2 f := l2_nonneg
  change ∑ i, z i ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  apply hsum.trans
  calc
    _ ≤ 12 * (d/h) * (6 * l2 f ^ 2) := by
      apply mul_le_mul (w_sum m hh hd ha) _ _ (by unfold d; positivity)
      · refine w_mass (m := m) hf hh hd (hb.trans ?_) ha
        gcongr; unfold d; linarith
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i).le (sq_nonneg _)
    _ = 72 * (1+D/h) * l2 f ^ 2 := by unfold d; rw [add_div, div_self hh.ne']; ring
    _ ≤ _ := by
      rw [mul_pow (10 * _), mul_pow, sq_sqrt (by positivity)]
      gcongr; norm_num

lemma Packs.of_moment {I : Set ℝ} (hf : Continuous f) (hI : IsCompact I)
    (hh : 0 < h) (hD : 0 ≤ D)
    (hb : ∫ x in I, ‖f x‖^2 * (x-m)^2 ≤ D^2 * l2 f (volume.restrict I) ^ 2) :
    Packs (I.indicator f) h (10 * √(1+D/h) * l2 f (volume.restrict I)) := by
  rw [← l2_indicator hI.measurableSet]
  apply Packs.of_center (m := m) (Short.of_cont_indicator hf hI) hh hD
  rw [l2_indicator hI.measurableSet]
  rw [← integral_indicator hI.measurableSet] at hb
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall ?_))) hb
  intro x
  by_cases hx : x ∈ I <;> simp [hx]

lemma Packs.of_radius (hf : Short f) (hh : 0 < h) (hD : 0 ≤ D)
    (hs : ∀ x ∈ Function.support f, |x-m| ≤ D) :
    Packs f h (10 * √(1+D/h) * l2 f) := by
  apply Packs.of_center (m := m) hf hh hD
  rw [l2_sq, ← integral_const_mul]
  apply integral_mono (sq_int hf m) ((l2_integrable hf.mem).const_mul _)
  intro x
  dsimp
  by_cases hx : f x = 0
  · simp [hx]
  rw [mul_comm, ← sq_abs (x-m)]
  gcongr
  exact hs x hx

lemma Packs.of_zone {I : Set ℝ} {Y : ℝ} (hf : Continuous f)
    (hI : Zone Y I) (hh : 0 < h) (hY : 0 ≤ Y) :
    Packs (I.indicator f) h (10 * √(1+(2*Y)/h) * l2 f (volume.restrict I)) := by
  rw [← l2_indicator hI.meas]
  refine Packs.of_radius (m := 0) (Short.of_cont_indicator hf hI.compact) hh
    (by positivity) ?_
  intro x hx
  rw [sub_zero]
  exact hI.abs_le (by by_contra hnot; exact hx (indicator_of_notMem hnot _))

lemma Packs.resize {C : ℝ} (p : Packs f D C) (hf : Short f) (hD : 0 < D) (hh : 0 < h) :
    Packs f h (10 * √(1+D/h) * C) := by
  obtain ⟨k, G, hG, supp, he, hm⟩ := p.split hf hD
  rw [he]
  have hc (i : Fin k) : Packs (G i) h (10 * √(1+D/h) * l2 (G i)) := by
    obtain ⟨a, ha⟩ := supp i
    refine Packs.of_radius (m := a) (hG i) hh hD.le ?_
    intro x hx
    obtain ⟨hl, hu⟩ := ha hx
    rw [abs_le]; constructor <;> linarith
  apply (Packs.sum hG hc).mono
  rw [← Finset.mul_sum]
  gcongr

variable {Y β β' Z Z' C : ℝ} {I : Set ℝ}

/-- Subdividing more as Z increases. -/
lemma Packs.raise (p : Packs f (H Y β) (C * Y ^ B Z))
    (hf : Short f) (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hZ : Z ≤ Z') (hb : β' - β ≤ Z' - Z) :
    Packs f (H Y β') (20 * C * Y ^ B Z') := by
  have h : 1 + H Y β / H Y β' ≤ 4 * Y^(Z'-Z) := by
    unfold H
    rw [← rpow_sub (by positivity)]
    have h1 : 1 ≤ Y^(Z'-Z) := one_le_rpow hY (sub_nonneg.mpr hZ)
    linarith [rpow_le_rpow_of_exponent_le hY
      (show 1 - β - (1 - β') ≤ Z'-Z by linarith)]
  have hs := sqrt_le_sqrt h
  rw [sqrt_mul (by norm_num), sqrt_eq_rpow (Y ^ _), ← rpow_mul (by positivity)] at hs
  rw [show √(4:ℝ) = 2 from (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
    show (Z'-Z)*(1/2) = B Z' - B Z by unfold B; ring] at hs
  apply (p.resize hf (by unfold H; positivity) (by unfold H; positivity)).mono
  calc
    _ ≤ 10 * (2 * Y^(B Z' - B Z)) * (C * Y^B Z) := by gcongr
    _ = _ := by
      rw [rpow_sub (by positivity)]
      field_simp; ring

/-- Trivial L² target suffices for all parameters. -/
lemma Packs.of_trivial (hf : Continuous f) (hI : Zone Y I)
    (hY : 1 ≤ Y) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hb : β ≤ Z)
    (hm : l2 f (volume.restrict I) ≤ C * √Y) :
    Packs (I.indicator f) (H Y β) (400 * C * Y ^ B Z) := by
  have p : Packs (I.indicator f) (H Y 0) (20 * C * Y ^ B 0) := by
    rw [H, sub_zero, rpow_one]
    apply (Packs.of_zone hf hI (by positivity) (by positivity)).mono
    rw [mul_div_cancel_right₀ 2 (by positivity), show B 0 = 1/2 by norm_num [B],
      ← sqrt_eq_rpow, mul_assoc 20]
    exact mul_le_mul (by
      have : √(1+2:ℝ) ≤ 2 := (sqrt_le_iff).mpr (by norm_num)
      linarith) hm l2_nonneg (by norm_num)
  rw [show 400*C = 20 * (20*C) by ring]
  exact p.raise (Short.of_cont_indicator hf hI.compact) (by positivity) hY hZ (by linarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
