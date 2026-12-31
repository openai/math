module

public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Frequencies on the torus

Trigonometric modes and their frequencies; summation bounds for
power-law tails on the lattice, independent of differentiation order.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open scoped ComplexConjugate
open scoped FastNormed FastVector

/-! ## Characters -/

section

variable {d : ℕ} {n : WithTop ℕ∞}
variable (L : ℝ) (k l : Fin d → ℤ) (x y : V d)

@[simp] theorem perFreq_apply (i : Fin d) :
    perFreq L k i = (2 * Real.pi / L) * k i := rfl

@[simp] theorem perFreq_zero : perFreq (d := d) L 0 = 0 := perShift_zero _

@[simp] theorem perFreq_neg : perFreq L (-k) = -perFreq L k := perShift_neg _ k

theorem perFreq_add : perFreq L (k + l) = perFreq L k + perFreq L l := perShift_add _ k l

theorem perFreq_ne_zero {L : ℝ} {k : Fin d → ℤ} (hL : 0 < L) (hk : k ≠ 0) :
    perFreq L k ≠ 0 := by
  have h : 0 < 2 * Real.pi / L := div_pos (mul_pos (by norm_num) Real.pi_pos) hL
  exact norm_pos_iff.mp ((abs_pos.mpr h.ne').trans_le (norm_perShift_lower _ hk))

theorem perChar_add : perChar L (k + l) x = perChar L k x * perChar L l x := by
  simp [perChar, perFreq_add, dot_add_left, add_mul, Complex.exp_add]

theorem perChar_add_right : perChar L k (x + y) = perChar L k x * perChar L k y := by
  simp [perChar, dot_add_right, add_mul, Complex.exp_add]

@[simp] theorem perChar_zero : perChar L 0 x = 1 := by simp [perChar]

@[simp] theorem perChar_zero_right : perChar L k 0 = 1 := by simp [perChar]

theorem perChar_neg : perChar L (-k) x = conj (perChar L k x) := by
  simp [perChar, ← Complex.exp_conj]

theorem perChar_neg_right : perChar L k (-x) = perChar L (-k) x := by simp [perChar]

@[simp] theorem norm_perChar : ‖perChar L k x‖ = 1 := by simp [perChar, Complex.norm_exp]

theorem isPer_perChar : IsPer L (perChar L k) := by
  by_cases h : L = 0
  · intro i x; simp [h]
  intro i x
  rw [perChar_add_right]
  suffices h' : perChar L k (L • unitVec i) = 1 by rw [h', mul_one]
  rw [perChar, dot_smul_right, dot_unitVec_right, perFreq_apply, Complex.exp_eq_one_iff]
  refine ⟨k i, ?_⟩
  rw [← mul_assoc, mul_div_cancel₀ _ h]
  push_cast; ring

private def phase : V d →L[ℝ] ℂ :=
  (dotCLM ℝ (perFreq L k)).smulRight Complex.I

private theorem phase_eq : phase L k x = (dot (perFreq L k) x : ℝ) * Complex.I := rfl

theorem contDiff_perChar : ContDiff ℝ n (perChar L k) :=
  (phase L k).contDiff.cexp

theorem continuous_perChar : Continuous (perChar L k) :=
  (contDiff_perChar (n := 0) L k).continuous

theorem fderiv_perChar (v : V d) :
    fderiv ℝ (perChar L k) x v = (dot (perFreq L k) v : ℝ) * Complex.I * perChar L k x := by
  rw [← phase_eq, mul_comm]
  exact congrArg (fun A : V d →L[ℝ] ℂ => A v)
    ((phase L k).hasFDerivAt (x := x)).cexp.fderiv

theorem partialDeriv_perChar (i : Fin d) :
    partialDeriv i (perChar L k) x = (perFreq L k i : ℝ) * Complex.I * perChar L k x := by
  rw [partialDeriv, fderiv_perChar, dot_unitVec_right]

/-! ## The real (Hartley) basis -/

@[simp] theorem perCas_zero : perCas L 0 x = 1 := by simp [perCas]

@[simp] theorem perCas_zero_right : perCas L k 0 = 1 := by simp [perCas]

theorem perCas_neg_right : perCas L k (-x) = perCas L (-k) x := by
  simp [perCas, perChar_neg_right]

theorem perChar_re : (perChar L k x).re = (perCas L k x + perCas L (-k) x) / 2 := by
  simp [perCas, perChar_neg]; ring

theorem perChar_im : (perChar L k x).im = (perCas L k x - perCas L (-k) x) / 2 := by
  simp [perCas, perChar_neg]

theorem perCas_mul :
    perCas L k x * perCas L l x =
      (perCas L (k - l) x + perCas L (l - k) x + perCas L (k + l) x -
        perCas L (-(k + l)) x) / 2 := by
  simp only [perCas, sub_eq_add_neg, perChar_add, perChar_neg, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem perCas_add_right :
    perCas L k (x + y) =
      perCas L k x * (perChar L k y).re + perCas L (-k) x * (perChar L k y).im := by
  simp [perCas, perChar_add_right, perChar_neg]; ring

theorem norm_perCas_le : ‖perCas L k x‖ ≤ 2 := by
  apply (norm_add_le ..).trans
  exact (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans_eq
    (by rw [norm_perChar]; norm_num)

theorem isPer_perCas : IsPer L (perCas L k) :=
  (isPer_perChar L k).comp (fun z => z.re + z.im)

theorem contDiff_perCas : ContDiff ℝ n (perCas L k) :=
  (Complex.reCLM + Complex.imCLM).contDiff.comp (contDiff_perChar L k)

theorem continuous_perCas : Continuous (perCas L k) :=
  (contDiff_perCas (n := 0) L k).continuous

theorem fderiv_perCas (v : V d) :
    fderiv ℝ (perCas L k) x v = dot (perFreq L k) v * perCas L (-k) x := by
  let R := Complex.reCLM + Complex.imCLM
  have hd := (contDiff_perChar L k).differentiable one_ne_zero x
  change fderiv ℝ (R ∘ perChar L k) x v = _
  rw [(R.hasFDerivAt.comp x hd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_perChar]
  simp [R, perCas, perChar_neg]
  ring

theorem partialDeriv_perCas (i : Fin d) :
    partialDeriv i (perCas L k) x = perFreq L k i * perCas L (-k) x := by
  rw [partialDeriv, fderiv_perCas, dot_unitVec_right]

/-! ## Separation -/

private theorem perChar_one_unit {L : ℝ} (hL : 0 < L) (x : V d) (i : Fin d)
    (h : perChar L (Pi.single i 1) x = 1) : ∃ m : ℤ, x i = L * m := by
  rw [perChar, perFreq, perShift_unit, dot_smul_left, dot_unitVec_left,
    Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  rw [← mul_assoc] at hm
  have r : 2 * Real.pi / L * x i = m * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hm
  refine ⟨m, mul_left_cancel₀ (show 2 * Real.pi / L ≠ 0 by positivity) ?_⟩
  rw [r, ← mul_assoc (2 * Real.pi / L), div_mul_cancel₀ _ hL.ne', mul_comm]

/-- Characters for the coordinate frequencies detect all nonzero points
of the torus. -/
theorem perDist_zero_of_perChar {L : ℝ} (hL : 0 < L) {z : V d}
    (h : ∀ i : Fin d, perChar L (Pi.single i 1) z = 1) :
    perDist L 0 z = 0 := by
  choose m hm using fun i => perChar_one_unit hL z i (h i)
  exact (perDist_eq_zero hL).mpr ⟨m, by rw [zero_add]; ext i; exact (hm i).symm⟩

end

/-! ## Frequency estimates -/

variable {d s : ℕ} {L R : ℝ} {k : Fin d → ℤ}

theorem norm_perFreq_le (hL : 0 < L) (k : Fin d → ℤ) :
    ‖perFreq L k‖ ≤ d * (2 * Real.pi / L * ‖k‖) :=
  (norm_perShift_le ..).trans_eq (by rw [abs_of_pos (by positivity : 0 < 2 * Real.pi / L)])

theorem norm_perFreq_ge (k : Fin d → ℤ) :
    2 * Real.pi / L * ‖k‖ ≤ ‖perFreq L k‖ :=
  (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans (norm_perShift_ge ..)

theorem norm_le_mul_norm_perFreq (hL : 0 < L) (k : Fin d → ℤ) :
    ‖k‖ ≤ L * ‖perFreq L k‖ := by
  rw [← div_le_iff₀' hL, div_eq_inv_mul, ← one_div]
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [Real.two_le_pi]) hL.le)
    (norm_nonneg _)).trans (norm_perFreq_ge k)

/-! ## Lattice sums -/

/-- The weight 1 on a box, decaying like a power outside. -/
def perWeight (R : ℝ) (s : ℕ) (k : Fin d → ℤ) : ℝ :=
  (R / max R ‖k‖) ^ s

theorem perWeight_mem (hR : 0 < R) (s : ℕ) (k : Fin d → ℤ) :
    perWeight R s k ∈ Set.Icc 0 1 :=
  ⟨pow_nonneg (by positivity) _, pow_le_one₀ (by positivity)
    ((div_le_one (by positivity)).mpr (le_max_left ..))⟩

private theorem perWeight_scale (hR : 1 ≤ R) (hk : 2 * R ≤ ‖k‖) (s : ℕ) :
    2 ^ s * perWeight R s k = perWeight (2 * R) s k := by
  have hk' : R ≤ ‖k‖ := (by linarith only [hR] : R ≤ 2 * R).trans hk
  rw [perWeight, perWeight, max_eq_right hk', max_eq_right hk, ← mul_pow, mul_div_assoc]

theorem card_le_of_norm_le {t : Finset (Fin d → ℤ)} (hR : 0 ≤ R)
    (ht : ∀ k ∈ t, ‖k‖ ≤ R) : t.card ≤ (2 * R + 1) ^ d := by
  have hsub : t ⊆ perModes d ⌊R⌋₊ := fun k hk =>
    mem_perModes_iff_lt.mpr ((ht k hk).trans_lt (Nat.lt_floor_add_one R))
  apply (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)).trans
  rw [card_perModes]
  push_cast
  gcongr
  exact Nat.floor_le hR

private theorem inner_bound (hR : 1 ≤ R) (s : ℕ) {t : Finset (Fin d → ℤ)}
    (ht : ∀ k ∈ t, ‖k‖ ≤ 2 * R) :
    ∑ k ∈ t, perWeight R s k ≤ (5 * R) ^ d := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  apply (Finset.sum_le_card_nsmul _ _ _ (fun k _ => (perWeight_mem hR' s k).2)).trans
  rw [nsmul_eq_mul, mul_one]
  exact (card_le_of_norm_le (by positivity) ht).trans
    (pow_le_pow_left₀ (by positivity) (by linarith only [hR]) d)

-- Split at twice R. Inside, use the point count; outside, dilate R and use
-- induction (gain at least 1/2 since s > d).

private theorem weight_aux (hs : d < s) (n : ℕ) (hR : 1 ≤ R)
    (t : Finset (Fin d → ℤ)) (ht : ∀ k ∈ t, ‖k‖ ≤ 2 ^ n * R) :
    ∑ k ∈ t, perWeight R s k ≤ 2 * (5 * R) ^ d := by
  induction n generalizing R t with
  | zero =>
    have : 0 < R := zero_lt_one.trans_le hR
    apply (inner_bound hR s fun k hk => (ht k hk).trans (by rw [pow_zero]; gcongr; norm_num)).trans
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  | succ n ih =>
    rw [← Finset.sum_filter_add_sum_filter_not t (fun k => ‖k‖ ≤ 2 * R), two_mul ((5 * R) ^ d)]
    apply add_le_add (inner_bound hR s fun k hk => (Finset.mem_filter.mp hk).2)
    let u := t.filter (fun k => ¬‖k‖ ≤ 2 * R)
    have hu : ∀ k ∈ u, ‖k‖ ≤ 2 ^ n * (2 * R) := by
      intro k hk; rw [← mul_assoc, ← pow_succ]; exact ht k (Finset.mem_filter.mp hk).1
    have : 0 < R := zero_lt_one.trans_le hR
    apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ s by positivity)
    calc
      _ = ∑ k ∈ u, perWeight (2 * R) s k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk =>
          perWeight_scale hR (not_le.mp (Finset.mem_filter.mp hk).2).le s
      _ ≤ 2 * (5 * (2 * R)) ^ d := ih (by linarith only [hR]) u hu
      _ = 2 ^ (d + 1) * (5 * R) ^ d := by
        rw [mul_left_comm 5, mul_pow, ← mul_assoc, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by positivity)

theorem sum_perWeight_le (hs : d < s) (hR : 1 ≤ R) (t : Finset (Fin d → ℤ)) :
    ∑ k ∈ t, perWeight R s k ≤ 2 * (5 * R) ^ d := by
  obtain ⟨C, hC⟩ := (t.image (fun k => ‖k‖)).exists_le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  exact weight_aux hs n hR t fun k hk =>
    (hC _ (Finset.mem_image_of_mem _ hk)).trans
      (hn.le.trans (le_mul_of_one_le_right (by positivity) hR))

theorem summable_perWeight (hs : d < s) (hR : 1 ≤ R) :
    Summable (perWeight (d := d) R s) :=
  summable_of_sum_le (fun k => (perWeight_mem (zero_lt_one.trans_le hR) s k).1)
    (sum_perWeight_le hs hR)

variable {A C : ℝ} (hL : 0 < L)
include hL

theorem le_perWeight_tail (hR : 0 < R) (hk : R ≤ ‖k‖)
    (hA : 0 ≤ A) (h : ‖perFreq L k‖ ^ s * A ≤ C) :
    A ≤ perWeight R s k * ((L / R) ^ s * C) := by
  have pos := hR.trans_le hk
  rw [perWeight, max_eq_right hk, ← mul_assoc, ← mul_pow,
    show R / ‖k‖ * (L / R) = L / ‖k‖ by field_simp,
    div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos pos _)]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ pos.le (norm_le_mul_norm_perFreq hL k) s) hA).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hL.le _)

theorem sum_le_perFreq_tail (hs : d < s) (hR : 1 ≤ R)
    {t : Finset (Fin d → ℤ)} (ht : ∀ k ∈ t, R ≤ ‖k‖) (hC : 0 ≤ C)
    {a : (Fin d → ℤ) → ℝ} (ha : ∀ k ∈ t, 0 ≤ a k)
    (h : ∀ k ∈ t, ‖perFreq L k‖ ^ s * a k ≤ C) :
    ∑ k ∈ t, a k ≤ 2 * (5 * R) ^ d * ((L / R) ^ s * C) := by
  have pos := zero_lt_one.trans_le hR
  apply (Finset.sum_le_sum fun k hk =>
    le_perWeight_tail hL pos (ht k hk) (ha k hk) (h k hk)).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_perWeight_le hs hR _) (by positivity)

theorem summable_of_perFreq (hs : d < s)
    {a : (Fin d → ℤ) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : ∀ k, ‖perFreq L k‖ ^ s * a k ≤ C) :
    Summable a := by
  apply ((summable_perWeight hs le_rfl).mul_right ((L / 1) ^ s * C)).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  rw [Real.norm_of_nonneg (ha k)]
  exact le_perWeight_tail hL zero_lt_one (one_le_norm_index hk) (ha k) (h k)

theorem summable_inv_perFreq (hs : d < s) :
    Summable (fun k : Fin d → ℤ => ((1 + ‖perFreq L k‖) ^ s)⁻¹) := by
  apply summable_of_perFreq (C := 1) hL hs (fun k => by positivity)
  intro k
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  gcongr; exact le_add_of_nonneg_left zero_le_one

end RectangularTorus

end

end OAI.Analysis.Fourier
