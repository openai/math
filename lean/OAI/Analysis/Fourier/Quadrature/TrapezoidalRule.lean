module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OAI.Analysis.Fourier.Quadrature

@[expose] public noncomputable section

section
open _root_.Function

lemma periodic_fderiv (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {a : E} (h : Periodic f a) : Periodic (fderiv 𝕜 f) a :=
  fun _ => by rw [← fderiv_comp_add_right, funext h]

lemma periodic_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {a : 𝕜}
    (h : Periodic f a) : Periodic (deriv f) a :=
  (periodic_fderiv (h := h) 𝕜).comp (fun L => L 1)

end

section

open Function

/-- Integrate by parts `d` times; coarse constant. -/
lemma coeff_decay {f : ℝ → ℂ} {B : ℝ} {d : ℕ} (hf : ContDiff ℝ d f)
    (hp : Periodic f 1) (hb : ∀ x, ‖iteratedDeriv d f x‖ ≤ B) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffOn zero_lt_one f k‖ ≤ B / |(k : ℝ)| ^ d := by
  induction d generalizing f with
  | zero =>
    rw [fourierCoeffOn_eq_integral, pow_zero, div_one, sub_zero, div_one, one_smul]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun y => fourier (-k) (y : AddCircle (1 : ℝ)) • f y) (C := B) (by
        intro y _
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        simpa using hb y)
    simpa only [sub_zero, abs_one, mul_one] using h
  | succ d ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv] at hf
    have hp' : f 1 = f 0 := by simpa using hp 0
    rw [iteratedDeriv_succ'] at hb
    rw [fourierCoeffOn_of_hasDerivAt _ hk (fun x _ => (hf.1 x).hasDerivAt)
      (hf.2.2.continuous.intervalIntegrable _ _), hp', sub_self, mul_zero, zero_sub,
      Complex.ofReal_zero, Complex.ofReal_one, sub_zero, one_mul]
    rw [norm_mul, norm_neg, norm_div]
    rw [norm_one, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_intCast,
      Complex.norm_I, mul_one, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat,
      pow_succ']
    conv_rhs => rw [← one_mul B, ← div_mul_div_comm]
    refine mul_le_mul (one_div_le_one_div_of_le ?_ ?_) (ih hf.2.2 (periodic_deriv hp) hb)
      (norm_nonneg _) (by positivity)
    · exact abs_pos.mpr (by exact_mod_cast hk)
    · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])

lemma periodic_hasSum {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f 1)
    (hc : Summable (fourierCoeffOn zero_lt_one f)) (x : ℝ) :
    HasSum (fun k => fourierCoeffOn zero_lt_one f k * fourier k (x : AddCircle (1 : ℝ))) (f x) := by
  let g : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hp.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf⟩
  have he : fourierCoeffOn zero_lt_one f = fourierCoeff g := by
    funext k
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
    rw [sub_zero, zero_add]
    rfl
  rw [he]
  exact has_pointwise_sum_fourier_series_of_summable (f := g) (he ▸ hc) (x : AddCircle (1 : ℝ))

end

/-!
## Finite Fourier bands

Finite real Fourier support arithmetic. A band-limited function here is
simply a finite sum of cosine waves at specified frequencies. We allow
values in normed spaces.
-/

namespace Trapezoidal

open scoped Real

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Grid average. -/
def avg (n : ℕ) (f : ℝ → F) : F :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, f ((k : ℝ) / n)

/-- Real band; allows frequencies of either sign (no symmetry required). -/
inductive Band (Λ : Finset ℤ) : (ℝ → E) → Prop
| zero : Band Λ (fun _ => 0)
| wave {k : ℤ} (hk : k ∈ Λ) (φ : ℝ) (a : E) :
    Band Λ (fun x => Real.cos (2 * π * k * x + φ) • a)
| add {f g} (hf : Band Λ f) (hg : Band Λ g) : Band Λ (fun x => f x + g x)

namespace Band

variable {Λ Γ : Finset ℤ} {f g : ℝ → E}

lemma congr (hf : Band Λ f) (h : ∀ x, f x = g x) : Band Λ g :=
  funext h ▸ hf

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E} (hf : ∀ i ∈ s, Band Λ (f i)) :
    Band Λ (fun x => ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma dilate (hf : Band Λ f) (n : ℕ) (h : ∀ k ∈ Λ, k * n ∈ Γ) :
    Band Γ (fun x => f (n * x)) := by
  induction hf with
  | zero => exact zero
  | wave hk φ a =>
    apply (wave (h _ hk) φ a).congr
    intro x
    simp [mul_assoc]
  | add _ _ ih jh => exact add ih jh

lemma mono (hf : Band Λ f) (h : Λ ⊆ Γ) : Band Γ f := by
  simpa using hf.dilate 1 (Γ := Γ) (fun _ hk => by simpa using h hk)

lemma map (hf : Band Λ f) (A : E →ₗ[ℝ] F) : Band Λ (fun x => A (f x)) := by
  induction hf with
  | zero => simp only [map_zero]; exact zero
  | wave hk φ a => simp only [map_smul]; exact wave hk φ (A a)
  | add _ _ ih jh => simp only [map_add]; exact add ih jh

lemma smul (hf : Band Λ f) (t : ℝ) : Band Λ (fun x => t • f x) :=
  hf.map (t • LinearMap.id)

lemma modulate (hf : Band Λ f) (k : ℤ) (φ : ℝ)
    (h : ∀ l ∈ Λ, k + l ∈ Γ ∧ k - l ∈ Γ) :
    Band Γ (fun x => Real.cos (2 * π * k * x + φ) • f x) := by
  induction hf with
  | zero => simp only [smul_zero]; exact zero
  | add _ _ ih jh => simp only [smul_add]; exact add ih jh
  | wave hl ψ a =>
    refine ((add (wave (h _ hl).1 (φ + ψ) a) (wave (h _ hl).2 (φ - ψ) a)).smul (1 / 2)).congr ?_
    intro x
    rw [← add_smul, smul_smul, smul_smul, Real.cos_add_cos]
    congr 1
    push_cast
    ring_nf

/-- Applying a Fourier sum of operators to a Fourier sum of vectors. -/
lemma eval {L : ℝ → E →L[ℝ] F} (hL : Band Γ L) (hf : Band Λ f) {Δ : Finset ℤ}
    (h : ∀ k ∈ Γ, ∀ l ∈ Λ, k + l ∈ Δ ∧ k - l ∈ Δ) :
    Band Δ (fun x => L x (f x)) := by
  induction hL with
  | zero => exact zero
  | add _ _ ih jh => exact add ih jh
  | wave hk φ A => exact (hf.map A.toLinearMap).modulate _ _ (h _ hk)

end Band

/-! ## Quadrature -/

open Complex (I)

private lemma sum_cos_eq_zero {n : ℕ} {k : ℤ} (hn : 0 < n) (hk : ¬ (n : ℤ) ∣ k) (z φ : ℝ) :
    ∑ i : Fin n, Real.cos (2 * π * k * (z + i / n) + φ) = 0 := by
  -- Real part of a geometric series.
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hid : 2 * π * I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero)
      Complex.I_ne_zero
  let a := (k : ℂ) / n * (2 * π * I)
  have ne : Complex.exp a ≠ 1 := by
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨l, h⟩
    have h' := mul_right_cancel₀ hid h
    rw [div_eq_iff hn', mul_comm] at h'
    exact hk ⟨l, by exact_mod_cast h'⟩
  have pow : Complex.exp a ^ n = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by dsimp [a]; field_simp⟩
  have phase (i : ℕ) : Complex.exp (↑(2 * π * k * (z + i / n) + φ : ℝ) * I) =
      Complex.exp ((2 * π * k * z + φ) * I) * Complex.exp a ^ i := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [a]
    ring
  simp_rw [← Complex.exp_ofReal_mul_I_re, phase]
  rw [← Complex.re_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq ne, pow,
    sub_self, zero_div, mul_zero, Complex.zero_re]

/-- No nonzero frequency in Λ is divisible by n. -/
def Avoid (n : ℕ) (Λ : Finset ℤ) : Prop :=
  ∀ k ∈ Λ, k ≠ 0 → ¬ (n : ℤ) ∣ k

lemma avg_add (n : ℕ) (f g : ℝ → E) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by
  rw [avg, Finset.sum_add_distrib, smul_add]; rfl

lemma Band.continuous {Λ : Finset ℤ} {f : ℝ → E} (hf : Band Λ f) : Continuous f := by
  induction hf <;> fun_prop

/-- Exactness away from resonances, also for any translate of the grid. -/
lemma Band.avg_eq [CompleteSpace E] {Λ : Finset ℤ} {f : ℝ → E} (hf : Band Λ f)
    {n : ℕ} (hn : 0 < n) (h : Avoid n Λ) (z : ℝ) :
    avg n (fun x => f (z + x)) = ∫ x in (0 : ℝ)..1, f x := by
  induction hf with
  | zero => simp only [avg, Finset.sum_const_zero, smul_zero, intervalIntegral.integral_zero]
  | add hf hg ih jh =>
    rw [avg_add, ih, jh, intervalIntegral.integral_add
      (hf.continuous.intervalIntegrable ..) (hg.continuous.intervalIntegrable ..)]
  | @wave k hk φ a =>
    by_cases hk0 : k = 0
    · subst k
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simp [avg, ← Nat.cast_smul_eq_nsmul ℝ, hn']
    · have ne : 2 * π * k ≠ 0 := by
        exact mul_ne_zero (by positivity) (by exact_mod_cast hk0)
      unfold avg
      rw [← Finset.sum_smul, sum_cos_eq_zero hn (h _ hk hk0),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_comp_mul_add _ ne,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
          (Real.continuous_cos.intervalIntegrable ..),
        mul_one, mul_zero, zero_add, add_comm _ φ, mul_comm (2 * π),
        Real.sin_add_int_mul_two_pi]
      simp only [zero_smul, smul_zero, sub_self]

/-- Quadrature error controlled by the cost of approximation by a non-resonant band. -/
lemma error_bound [CompleteSpace F] {f g : ℝ → F} {Λ : Finset ℤ} {n : ℕ} {C : ℝ}
    (hn : 0 < n) (ha : Avoid n Λ) (hf : Continuous f) (hg : Band Λ g)
    (err : ∀ x, ‖f x - g x‖ ≤ C) (z : ℝ) :
    ‖avg n (fun x => f (z + x)) - ∫ x in (0 : ℝ)..1, f x‖ ≤ 2 * C := by
  rw [two_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (avg n fun x => g (z + x)) _).trans
  apply add_le_add
  · rw [avg, avg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv,
      Real.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    refine (norm_sum_le_of_le _ (n := fun _ => C) ?_).trans (by simp)
    exact fun _ _ => err _
  · rw [hg.avg_eq hn ha, norm_sub_rev,
      ← intervalIntegral.integral_sub (hf.intervalIntegrable ..)
        (hg.continuous.intervalIntegrable ..)]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (fun x _ => err x)

/-! ## Fourier low-pass truncation -/

open Function

/-- Real Fourier contribution at frequency k. -/
def mode (f : ℝ → E) (k : ℤ) (x : ℝ) : E :=
  ∫ y in (0 : ℝ)..1, Real.cos (2 * π * k * (x - y)) • f y

def window (T : ℕ) : Finset ℤ := Finset.Icc (-(T : ℤ)) T

lemma mem_window {T : ℕ} {k : ℤ} : k ∈ window T ↔ |k| ≤ T :=
  Finset.mem_Icc.trans abs_le.symm

/-- Fourier partial sum over frequencies of absolute value ≤ `T`. -/
def low (T : ℕ) (f : ℝ → E) (x : ℝ) : E :=
  ∑ k ∈ window T, mode f k x

lemma low_band {f : ℝ → E} (hf : Continuous f) (T : ℕ) :
    Band (window T) (low T f) := by
  unfold low
  apply Band.sum
  intro k hk
  let a := ∫ y in (0 : ℝ)..1, Real.cos (2 * π * k * y) • f y
  let b := ∫ y in (0 : ℝ)..1, Real.sin (2 * π * k * y) • f y
  apply (Band.add (.wave hk 0 a) (.wave hk (-(π / 2)) b)).congr
  intro x
  dsimp [a, b, mode]
  rw [add_zero, ← sub_eq_add_neg, Real.cos_sub_pi_div_two,
    ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro y _
    beta_reduce
    rw [smul_smul, smul_smul, ← add_smul, mul_sub, Real.cos_sub]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

def tailFactor : ℝ :=
  ∑' k : ℤ, 1 / (k : ℝ) ^ 2

private lemma complex_tail {f : ℝ → ℂ} {B : ℝ} {d : ℕ}
    (hf : ContDiff ℝ (d + 2 : ℕ) f) (hp : Periodic f 1)
    (hb : ∀ x, ‖iteratedDeriv (d + 2) f x‖ ≤ B) {T : ℕ}
    {R : ℝ} (hR : 0 < R) (hT : R ≤ T) (x : ℝ) :
    ‖f x - ∑ k ∈ window T,
      fourierCoeffOn zero_lt_one f k * fourier k (x : AddCircle (1 : ℝ))‖ ≤
      B / R ^ d * tailFactor := by
  -- Bound inversion tail by the k^(-2) majorant for |k| > T ≥ R.
  let c := fourierCoeffOn zero_lt_one f
  let bound (k : ℤ) := B / R ^ d * (1 / (k : ℝ) ^ 2)
  have hb0 : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hdec (k : ℤ) (hk : k ∉ window T) : ‖c k‖ ≤ bound k := by
    have hk' : (T : ℝ) < |(k : ℝ)| := by exact_mod_cast not_le.mp (mt mem_window.mpr hk)
    have hk0 : k ≠ 0 := by exact_mod_cast abs_pos.mp ((hR.trans_le hT).trans hk')
    refine (coeff_decay hf hp hb hk0).trans ?_
    rw [pow_add, sq_abs, div_mul_eq_div_div]
    dsimp [bound]
    rw [mul_one_div]
    gcongr
    exact hT.trans hk'.le
  have hmajor : HasSum bound (B / R ^ d * tailFactor) :=
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).hasSum.mul_left _
  have hbnd := (window T).hasSum_iff_compl.mp hmajor
  have hc : Summable c := (window T).summable_compl_iff.mp
    (hbnd.summable.of_norm_bounded fun k => hdec k k.2)
  have hsum := (window T).hasSum_iff_compl.mp (periodic_hasSum hf.continuous hp hc x)
  refine (hsum.norm_le_of_bounded hbnd ?_).trans (sub_le_self _ ?_)
  · intro k
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    exact hdec k k.2
  · exact Finset.sum_nonneg fun k _ => by unfold bound; positivity

private lemma dual_mode [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (L : E →L[ℝ] ℝ)
    (k : ℤ) (x : ℝ) :
    (fourierCoeffOn zero_lt_one (fun y => (L (f y) : ℂ)) k *
      fourier k (x : AddCircle (1 : ℝ))).re = L (mode f k x) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul, fourier_coe_apply, Complex.ofReal_one]
  rw [← intervalIntegral.integral_mul_const, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm, mode, ← L.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_congr
    intro y _
    beta_reduce
    rw [map_smul, Complex.reCLM_apply, mul_right_comm, ← Complex.exp_add, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, smul_eq_mul,
      ← Complex.exp_ofReal_mul_I_re]
    push_cast
    ring_nf
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

/-- High-order Fourier truncation estimate, also for Banach-valued functions
(by testing against a dual vector). -/
lemma norm_sub_low_le [CompleteSpace E] {f : ℝ → E} {B : ℝ} {d : ℕ}
    (hf : ContDiff ℝ (d + 2 : ℕ) f) (hp : Periodic f 1)
    (hb : ∀ x, ‖iteratedFDeriv ℝ (d + 2) f x‖ ≤ B) {T : ℕ}
    {R : ℝ} (hR : 0 < R) (hT : R ≤ T) (x : ℝ) :
    ‖f x - low T f x‖ ≤ B / R ^ d * tailFactor := by
  -- Test the error and then pull the test through the sum.
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (f x - low T f x)
  let g := (Complex.ofRealCLM.comp L) ∘ f
  have hd (y) : ‖iteratedDeriv (d + 2) g y‖ ≤ B := by
    unfold g
    rw [iteratedDeriv_eq_iteratedFDeriv, ContinuousLinearMap.iteratedFDeriv_comp_left _
      hf.contDiffAt le_rfl]
    change ‖(L ((iteratedFDeriv ℝ (d + 2) f y) (fun _ => 1)) : ℂ)‖ ≤ B
    rw [Complex.norm_real, ← iteratedDeriv_eq_iteratedFDeriv]
    refine (L.le_of_opNorm_le hL _).trans ?_
    rw [one_mul, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb _
  have h := (Complex.re_le_norm _).trans (complex_tail
    ((Complex.ofRealCLM.comp L).contDiff.comp hf) (hp.comp _) hd hR hT x)
  change L (f x - low T f x) = ‖_‖ at he
  rw [← he, map_sub, low, map_sum]
  simp_rw [← dual_mode hf.continuous]
  rw [Complex.sub_re, Complex.re_sum] at h
  exact h

end Trapezoidal

end

end OAI.Analysis.Fourier.Quadrature
