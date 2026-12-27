module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Transform of interval tests

It decays as the reciprocal of the frequency uniformly in the small
enlargement parameter; as the parameter vanishes we have pointwise
convergence as well.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set MeasureTheory Common
open scoped ComplexConjugate

variable {θ : ℝ} {s : ℂ}

lemma bandEnds_lt (hθ : |θ| ≤ 1/100) :
    Real.log (1-θ) < Real.log (3/2 + θ) :=
  Real.log_lt_log (by linarith [(abs_le.mp hθ).2]) (by linarith [(abs_le.mp hθ).1])

lemma bandEnds_lower (hθ : |θ| ≤ 1/100) :
    -1 ≤ Real.log (1-θ) := by
  have hl := (abs_le.mp hθ).2
  rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg, inv_eq_one_div]
  exact (one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le).trans (by linarith)

lemma bandEnds_upper (hθ : |θ| ≤ 1/100) :
    Real.log (3/2 + θ) ≤ 1 := by
  obtain ⟨_, _⟩ := abs_le.mp hθ
  rw [Real.log_le_iff_le_exp (by linarith)]
  linarith [Real.exp_one_gt_two]

lemma bandEnds_length (hθ : |θ| ≤ 1/100) :
    Real.log (3/2 + θ) - Real.log (1-θ) < Real.log 2 := by
  obtain ⟨_, _⟩ := abs_le.mp hθ
  rw [sub_lt_iff_lt_add, ← Real.log_mul (by norm_num) (by linarith)]
  exact Real.log_lt_log (by linarith) (by linarith)

lemma bandMellin_interval (hθ : |θ| ≤ 1/100) (s : ℂ) :
    bandMellin θ s =
      ∫ x : ℝ in Real.log (1-θ)..Real.log (3/2 + θ), Complex.exp ((s - 1)*x) := by
  rw [intervalIntegral.integral_of_le (bandEnds_lt hθ).le, integral_Ioc_eq_integral_Ioo]
  rfl

lemma bandMellin_eq (hθ : |θ| ≤ 1/100) (hs : s ≠ 1) :
    bandMellin θ s =
      (Complex.exp ((s - 1) * Real.log (3/2 + θ)) -
        Complex.exp ((s - 1) * Real.log (1-θ))) / (s - 1) := by
  rw [bandMellin_interval hθ, integral_exp_mul_complex (sub_ne_zero.mpr hs)]

lemma bandMellin_ne_zero (hθ : |θ| ≤ 1/100) (hs : s.re < 1) :
    bandMellin θ s ≠ 0 := by
  have h : s ≠ 1 := by rintro rfl; simp at hs
  rw [bandMellin_eq hθ h]
  refine div_ne_zero (sub_ne_zero.mpr (ne_of_apply_ne norm (ne_of_lt ?_))) (sub_ne_zero.mpr h)
  simpa [Complex.norm_exp] using
    mul_lt_mul_of_neg_left (bandEnds_lt hθ) (sub_neg.mpr hs)

lemma bandMellin_conj (θ : ℝ) (s : ℂ) :
    bandMellin θ (conj s) = conj (bandMellin θ s) := by
  simp [bandMellin, ← integral_conj, ← Complex.exp_conj]

lemma norm_bandMellin_le (hθ : |θ| ≤ 1/100) (hs : s.re ∈ Icc (-1) 2) :
    ‖bandMellin θ s‖ ≤ 36 / (1 + |s.im|) := by
  have ht := (bandEnds_lt hθ).le
  have hl := bandEnds_lower hθ
  have hu := bandEnds_upper hθ
  have h (x : ℝ) (hx : x ∈ Icc (Real.log (1-θ)) (Real.log (3/2 + θ))) :
      ‖Complex.exp ((s-1)*x)‖ ≤ 9 := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    have hab : (s.re-1) * x ≤ 1 + 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      rw [← mul_one (1 + 1 : ℝ)]
      gcongr
      · exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact abs_le.mpr ⟨hl.trans hx.1, hx.2.trans hu⟩
    refine (Real.exp_le_exp.mpr hab).trans ?_
    rw [Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  rw [le_div_iff₀ (by positivity), mul_add, mul_one]
  rw [show (36:ℝ) = 18 + 18 by norm_num]
  apply add_le_add
  · rw [bandMellin_interval hθ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 9) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le ht] at hx
      exact h x ⟨hx.1.le, hx.2⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
  · by_cases he : s = 1
    · subst s; norm_num
    have hi : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    apply (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
    rw [← norm_mul, bandMellin_eq hθ he, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
    apply (norm_sub_le ..).trans
    linarith [h _ ⟨ht, le_rfl⟩, h _ ⟨le_rfl, ht⟩]

lemma continuousAt_bandMellin (s : ℂ) :
    ContinuousAt (fun θ ↦ bandMellin θ s) 0 := by
  have hev : ∀ᶠ θ : ℝ in nhds 0, |θ| ≤ 1/100 := by
    exact continuous_abs.continuousAt.eventually (ge_mem_nhds (by norm_num))
  by_cases hs : s = 1
  · subst s
    have h : ContinuousAt (fun θ : ℝ ↦
        (Real.log (3/2 + θ) : ℂ) - Real.log (1-θ)) 0 := by fun_prop (disch := norm_num)
    apply h.congr_of_eventuallyEq
    filter_upwards [hev] with θ hθ
    simp [bandMellin_interval hθ, Complex.real_smul]
  have h : ContinuousAt (fun θ : ℝ ↦
      (Complex.exp ((s - 1) * Real.log (3/2 + θ)) -
        Complex.exp ((s - 1) * Real.log (1-θ))) / (s - 1)) 0 := by fun_prop (disch := norm_num)
  apply h.congr_of_eventuallyEq
  filter_upwards [hev] with θ hθ
  exact bandMellin_eq hθ hs

variable {G : Type*} {g g' : G}

lemma unitBand_eq_zero (θ t : ℝ) (h : g' ≠ g) : unitBand θ t g g' = 0 :=
  indicator_of_notMem (by simpa using h) _

lemma unitBand_self (θ t : ℝ) (g : G) (x : ℝ) :
    unitBand θ t g g x =
      (bandSet θ).indicator (fun y : ℝ ↦ Real.exp (-y / 2)) (x - t) := by
  simp [unitBand]

lemma unitBand_nonneg (θ t : ℝ) (g : G) : 0 ≤ unitBand θ t g :=
  indicator_nonneg (fun _ _ _ ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)

lemma unitBand_ne_zero {t x : ℝ} (h : unitBand θ t g g' x ≠ 0) :
    g' = g ∧ x - t ∈ bandSet θ := by
  obtain rfl : g' = g := by
    by_contra he
    exact h (by rw [unitBand_eq_zero θ t he]; rfl)
  rw [unitBand_self] at h
  exact ⟨rfl, support_indicator_subset h⟩

lemma unitBand_bvTest (θ t : ℝ) (g : G) : BVTest (unitBand θ t g) := by
  classical
  let f (a : G) := (bandSet θ).indicator (fun _ ↦ if a = g then (1:ℝ) else 0)
  have hf : BVTest f :=
    ⟨fun _ ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (support_indicator_subset.trans Ioo_subset_Icc_self),
      fun _ ↦ .indicator_const (by unfold bandSet; infer_instance) _⟩
  convert! (hf.exp_mul (-1/2)).comp_add (-t) using 1
  ext a x
  rw [← sub_eq_add_neg]
  by_cases h : a = g
  · subst a
    rw [unitBand_self]
    by_cases hx : x - t ∈ bandSet θ
    · simp only [f, ↓reduceIte, indicator_of_mem hx, mul_one]
      congr 1
      ring
    · simp [f, hx]
  · rw [unitBand_eq_zero _ _ h]
    simp [f, h]

lemma fourier_unitBand {G : Type} [Group G] [Finite G]
    (r : Irr G) (θ t : ℝ) (g : G) (s : ℂ) :
    fourier r (unitBand θ t g) s =
      ((Nat.card G : ℂ)⁻¹ * Complex.exp ((s - 1/2) * t) * bandMellin θ s) • r.matrix (g⁻¹) := by
  rw [fourier_single r g (fun _ h ↦ unitBand_eq_zero θ t h)]
  simp only [unitBand_self]
  rw [laplace_shift (fun x ↦ ↑((bandSet θ).indicator (fun y ↦ Real.exp (-y / 2)) x)), mul_assoc]
  congr 3
  rw [bandMellin, ← integral_indicator (show MeasurableSet (bandSet θ) from measurableSet_Ioo)]
  unfold laplace
  congr 1
  ext1 x
  by_cases hx : x ∈ bandSet θ
  · simp only [indicator_of_mem hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · simp [hx]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
