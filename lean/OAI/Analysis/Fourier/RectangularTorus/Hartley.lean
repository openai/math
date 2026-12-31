module

public import OAI.Analysis.Fourier.RectangularTorus.Char
public import OAI.Analysis.Fourier.RectangularTorus.Integral
import Mathlib.MeasureTheory.Integral.PeakFunction

/-! # Hartley coefficients and trigonometric approximation

Linearity, orthogonality, differentiation (costing the exact frequency length),
and uniqueness. We work with Banach-valued functions.

For approximation and uniqueness we use a trigonometric kernel concentrated
near zero. The corresponding smoothing yields a trigonometric polynomial
uniformly close to the original function; also, it kills any periodic continuous
function with all coefficients zero.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open _root_.MeasureTheory
open scoped FastNormed FastVector

/-! ## Orthogonality -/

section

variable {d : ℕ} {L : ℝ} (hL : 0 < L)
include hL

theorem perAvg_perChar (k : Fin d → ℤ) :
    perAvg L (perChar L k) = if k = 0 then 1 else 0 := by
  split
  next hk => rw [hk, funext (perChar_zero L), perAvg_const hL]
  next hk =>
    obtain ⟨i, hi⟩ : ∃ i, perFreq L k i ≠ 0 := by
      by_contra! h
      exact perFreq_ne_zero hL hk (by ext; exact h _)
    have h := integral_perBox_partialDeriv hL (contDiff_perChar L k) (isPer_perChar L k) i
    simp_rw [partialDeriv_perChar, integral_const_mul] at h
    have hz := (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi) Complex.I_ne_zero)
    rw [perAvg, hz, smul_zero]

theorem perAvg_perCas (k : Fin d → ℤ) :
    perAvg L (perCas L k) = if k = 0 then 1 else 0 := by
  change perAvg L (fun x => (Complex.reCLM + Complex.imCLM) (perChar L k x)) = _
  rw [perAvg_clm _ (continuous_integrableOn_perBox
    (hf := (continuous_perChar L k)) L), perAvg_perChar hL]
  split <;> simp

theorem perAvg_perCas_mul (k l : Fin d → ℤ) :
    perAvg L (fun x => perCas L k x * perCas L l x) = if k = l then 1 else 0 := by
  have hint (k : Fin d → ℤ) := continuous_integrableOn_perBox (hf := (continuous_perCas L k)) L
  simp_rw [perCas_mul, div_eq_inv_mul, ← smul_eq_mul (2 : ℝ)⁻¹]
  rw [perAvg_smul, perAvg_sub, perAvg_add, perAvg_add]
  · simp_rw [perAvg_perCas hL, neg_eq_zero, sub_eq_zero]
    simp only [eq_comm (a := l) (b := k)]
    rw [add_sub_cancel_right]
    split <;> norm_num
  · exact hint _
  · exact hint _
  · exact (hint _).add (hint _)
  · exact hint _
  · exact ((hint _).add (hint _)).add (hint _)
  · exact hint _

end

/-! ## Coefficients -/

section

variable {d : ℕ} {L : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V d → E}

variable {F 𝕜 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [RCLike 𝕜]

private theorem int (hf : Continuous f) (L : ℝ) (k : Fin d → ℤ) :
    IntegrableOn (fun x => perCas L k x • f x) (perBox L) :=
  continuous_integrableOn_perBox (hf := ((continuous_perCas L k).smul hf)) L

section
variable (L)

@[simp] theorem perHartley_zero (k : Fin d → ℤ) :
    perHartley L (0 : V d → E) k = 0 := by
  simp [perHartley, perAvg]

@[simp] theorem perHartley_at_zero (f : V d → E) : perHartley L f 0 = perAvg L f := by
  simp [perHartley]

theorem perHartley_add (hf : Continuous f) (hg : Continuous g) (k : Fin d → ℤ) :
    perHartley L (fun x => f x + g x) k = perHartley L f k + perHartley L g k := by
  simp_rw [perHartley, smul_add]; exact perAvg_add (int hf L k) (int hg L k)

theorem perHartley_sub (hf : Continuous f) (hg : Continuous g) (k : Fin d → ℤ) :
    perHartley L (fun x => f x - g x) k = perHartley L f k - perHartley L g k := by
  simp_rw [perHartley, smul_sub]; exact perAvg_sub (int hf L k) (int hg L k)

theorem perHartley_sum {ι : Type*} {s : Finset ι} {f : ι → V d → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (k : Fin d → ℤ) :
    perHartley L (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, perHartley L (f i) k := by
  simp_rw [perHartley, Finset.smul_sum]
  exact perAvg_sum fun i hi => int (hf i hi) L k

theorem perHartley_neg (f : V d → E) (k : Fin d → ℤ) :
    perHartley L (fun x => -f x) k = -perHartley L f k := by
  simp_rw [perHartley, smul_neg, perAvg_neg]

theorem perHartley_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) (k : Fin d → ℤ) :
    perHartley L (fun x => c • f x) k = c • perHartley L f k := by
  simp_rw [perHartley, ← smul_comm c, perAvg_smul]

theorem perHartley_clm [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[𝕜] F) (hf : Continuous f) (k : Fin d → ℤ) :
    perHartley L (fun x => A (f x)) k = A (perHartley L f k) := by
  rw [perHartley, perHartley, ← perAvg_clm A (int hf L k)]
  exact perAvg_congr fun x _ => ((A.restrictScalars ℝ).map_smul _ _).symm

end

variable (hL : 0 < L)
include hL

omit hL in
theorem norm_perMode_le (L : ℝ) (k : Fin d → ℤ) (x : V d) (v : E) :
    ‖perCas L k x • v‖ ≤ 2 * ‖v‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_perCas_le ..) (norm_nonneg _)

theorem norm_perHartley_le_const {C : ℝ} (hf : ∀ x ∈ perBox L, ‖f x‖ ≤ C) (k : Fin d → ℤ) :
    ‖perHartley L f k‖ ≤ 2 * C :=
  norm_perAvg_le_const hL fun x hx =>
    (norm_perMode_le ..).trans (mul_le_mul_of_nonneg_left (hf x hx) (by norm_num))

theorem norm_perHartley_le (hf : Continuous f) (k : Fin d → ℤ) :
    ‖perHartley L f k‖ ≤ 2 * perAvg L (fun x => ‖f x‖) := by
  rw [← smul_eq_mul, ← perAvg_smul]
  exact (norm_perAvg_le hL _).trans (perAvg_mono hL (int hf L k).norm
    (continuous_integrableOn_perBox (hf := ((continuous_const (y := (2 : ℝ))).smul hf.norm)) L)
    (fun _ _ => norm_perMode_le ..))

theorem perHartley_mode [CompleteSpace E] (l : Fin d → ℤ) (v : E) (k : Fin d → ℤ) :
    perHartley L (fun x => perCas L l x • v) k = if k = l then v else 0 := by
  simp_rw [perHartley, smul_smul, perAvg_smul_const, perAvg_perCas_mul hL]
  split <;> simp

theorem perHartley_const [CompleteSpace E] (v : E) (k : Fin d → ℤ) :
    perHartley L (fun _ => v) k = if k = 0 then v else 0 := by
  simpa using perHartley_mode hL 0 v k

theorem perHartley_mode_sum [CompleteSpace E] (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → E) (k : Fin d → ℤ) :
    perHartley L (fun x => ∑ l ∈ s, perCas L l x • c l) k = if k ∈ s then c k else 0 := by
  rw [perHartley_sum]
  · simp_rw [perHartley_mode hL, Finset.sum_ite_eq]
  · exact fun l _ => (continuous_perCas L l).smul continuous_const

omit hL in
theorem perAvg_perCas_add_smul (L : ℝ) (hf : Continuous f) (b : V d) (k : Fin d → ℤ) :
    perAvg L (fun x => perCas L k (x + b) • f x) =
      (perChar L k b).re • perHartley L f k + (perChar L k b).im • perHartley L f (-k) := by
  simp_rw [perCas_add_right, add_smul, mul_smul, ← smul_comm (perChar L k b).re,
    ← smul_comm (perChar L k b).im]
  rw [perAvg_add, perAvg_smul, perAvg_smul]; rfl
  · exact (int hf L k).smul (perChar L k b).re
  · exact (int hf L (-k)).smul (perChar L k b).im

theorem perHartley_comp_add_right (hf : Continuous f) (hp : IsPer L f)
    (b : V d) (k : Fin d → ℤ) :
    perHartley L (fun x => f (x + b)) k =
      (perChar L k b).re • perHartley L f k - (perChar L k b).im • perHartley L f (-k) := by
  rw [perHartley, ← perAvg_comp_add_right hL
    ((isPer_perCas L k).smul (hp.comp_add_right b)) (-b)]
  simp_rw [neg_add_cancel_right, perAvg_perCas_add_smul L hf, perChar_neg_right, perChar_neg,
    Complex.conj_re, Complex.conj_im, neg_smul, sub_eq_add_neg]

/-! ## Differentiation -/

theorem perHartley_fderiv_apply (hf : ContDiff ℝ 1 f) (hp : IsPer L f)
    (v : V d) (k : Fin d → ℤ) :
    perHartley L (fun x => fderiv ℝ f x v) k =
      -dot (perFreq L k) v • perHartley L f (-k) := by
  have h := integral_perBox_advect_bil hL (ContinuousLinearMap.lsmul ℝ ℝ) contDiff_const
    (contDiff_perCas L k) hf (IsPer.const v) (isPer_perCas L k) hp (coordDivergence_op.const _)
  simp_rw [ContinuousLinearMap.lsmul_apply, advect_eq_fderiv, fderiv_perCas, mul_smul,
    integral_smul] at h
  rw [perHartley, perHartley, perAvg, perAvg, smul_comm (-dot _ _), neg_smul, h,
    neg_neg]

theorem perHartley_partialDeriv (hf : ContDiff ℝ 1 f) (hp : IsPer L f)
    (i : Fin d) (k : Fin d → ℤ) :
    perHartley L (partialDeriv i f) k = -(perFreq L k i) • perHartley L f (-k) := by
  unfold partialDeriv
  rw [perHartley_fderiv_apply hL hf hp, dot_unitVec_right]

theorem perHartley_coordLaplacian (hf : ContDiff ℝ 2 f) (hp : IsPer L f)
    (k : Fin d → ℤ) :
    perHartley L (coordLaplacian f) k = (-‖perFreq L k‖ ^ 2) • perHartley L f k := by
  have hd i : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv hf i (by norm_num)
  have hc : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  unfold coordLaplacian
  rw [perHartley_sum L (fun i _ => continuous_partialDeriv_of_contDiff (hd i) i),
    PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_neg_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [perHartley_partialDeriv hL (hd i)
    (hp.partialDeriv i), perHartley_partialDeriv hL hc hp, neg_neg,
    perFreq_neg, PiLp.neg_apply, neg_neg, smul_smul,
    Real.norm_eq_abs, sq_abs, neg_mul, sq]

/-- For example `rw [curl_op.perHartley hL hf hp, curlSym]`. -/
theorem IsDiffOp.perHartley {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    [CompleteSpace E] [CompleteSpace F] {D : (V d → E) → V d → F}
    {A : Fin d → E →L[𝕜] F} {C : ℝ} (h : IsDiffOp D A C)
    (hf : ContDiff ℝ 1 f) (hp : IsPer L f) (k : Fin d → ℤ) :
    perHartley L (D f) k = -diffSym A (ofRealVec 𝕜 (perFreq L k)) (perHartley L f (-k)) := by
  rw [funext (h.apply f), perHartley_sum, diffSym, sum_apply, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [perHartley_clm L _ (continuous_partialDeriv_of_contDiff hf i),
      perHartley_partialDeriv hL hf hp, neg_smul,
      map_neg, smul_apply, ofRealVec_apply,
      ← RCLike.algebraMap_eq_ofReal, ← map_smul, algebraMap_smul]
  · exact fun i _ => (A i).continuous.comp (continuous_partialDeriv_of_contDiff hf i)

variable [CompleteSpace E]

theorem perHartley_fderiv (hf : ContDiff ℝ 1 f) (hp : IsPer L f) (k : Fin d → ℤ) :
    perHartley L (fderiv ℝ f) k =
      (innerSL ℝ (perFreq L k)).smulRight (-perHartley L f (-k)) := by
  ext v
  refine (perHartley_clm L (ContinuousLinearMap.apply ℝ E v)
    (hf.continuous_fderiv one_ne_zero) k).symm.trans ?_
  change perHartley L (fun x => fderiv ℝ f x v) _ = inner ℝ _ v • _
  rw [perHartley_fderiv_apply hL hf hp, dot_eq_inner, smul_neg, neg_smul]

theorem norm_perHartley_fderiv (hf : ContDiff ℝ 1 f) (hp : IsPer L f) (k : Fin d → ℤ) :
    ‖perHartley L (fderiv ℝ f) k‖ = ‖perFreq L k‖ * ‖perHartley L f (-k)‖ := by
  rw [perHartley_fderiv hL hf hp, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, norm_neg]

-- Taking operator norms in each derivative costs the exact frequency length.
-- Thus the only loss (independent of order) comes from our bound on |cas|.

theorem perHartley_decay (n : ℕ) (hf : ContDiff ℝ n f) (hp : IsPer L f) (k : Fin d → ℤ) :
    ‖perFreq L k‖ ^ n * ‖perHartley L f k‖ ≤
      2 * perAvg L (fun x => ‖iteratedFDeriv ℝ n f x‖) := by
  induction n generalizing E k with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using
      norm_perHartley_le hL hf.continuous k
  | succ n ih =>
    have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hc : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos n)
    simpa only [norm_perHartley_fderiv hL hc hp, perFreq_neg, norm_neg, neg_neg,
      norm_iteratedFDeriv_fderiv, pow_succ, mul_assoc] using ih hd hp.fderiv (-k)

theorem perHartley_decay_const (n : ℕ) (hf : ContDiff ℝ n f) (hp : IsPer L f)
    {C : ℝ} (h : ∀ x ∈ perBox L, ‖iteratedFDeriv ℝ n f x‖ ≤ C) (k : Fin d → ℤ) :
    ‖perFreq L k‖ ^ n * ‖perHartley L f k‖ ≤ 2 * C :=
  (perHartley_decay hL n hf hp k).trans (mul_le_mul_of_nonneg_left
    (perAvg_le_const hL (hf.continuous_iteratedFDeriv le_rfl).norm h) (by norm_num))

end

/-! ## Trigonometric polynomials -/

variable {d : ℕ} {L : ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V d → E}

/-- Trigonometric polynomials. -/
inductive PerTrig (L : ℝ) {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] : (V d → E) → Prop
  | mode (k : Fin d → ℤ) (v : E) : PerTrig L (fun x => perCas L k x • v)
  | add {f g : V d → E} : PerTrig L f → PerTrig L g → PerTrig L (fun x => f x + g x)

namespace PerTrig

theorem isPer (hf : PerTrig L f) : IsPer L f := by
  induction hf with
  | mode => exact (isPer_perCas _ _).smul (.const _)
  | add _ _ hf hg => exact hf.add hg

theorem contDiff (hf : PerTrig L f) {n : WithTop ℕ∞} : ContDiff ℝ n f := by
  induction hf with
  | mode => exact (contDiff_perCas ..).smul contDiff_const
  | add _ _ hf hg => exact hf.add hg

theorem continuous (hf : PerTrig L f) : Continuous f :=
  (hf.contDiff (n := 0)).continuous

theorem const (v : E) : PerTrig L (fun _ : V d => v) := by
  simpa using mode (L := L) (d := d) 0 v

theorem cas (k : Fin d → ℤ) : PerTrig L (perCas L k) := by
  simpa using mode (L := L) k (1 : ℝ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem clm (hf : PerTrig L f) (A : E →L[ℝ] F) :
    PerTrig L (fun x => A (f x)) := by
  induction hf with
  | mode => simp_rw [map_smul]; exact mode ..
  | add _ _ hf hg => simp_rw [map_add]; exact hf.add hg

theorem smul_const {a : V d → ℝ} (ha : PerTrig L a) (v : E) :
    PerTrig L (fun x => a x • v) :=
  ha.clm (ContinuousLinearMap.toSpanSingleton _ v)

theorem const_smul (hf : PerTrig L f) (c : ℝ) :
    PerTrig L (fun x => c • f x) :=
  hf.clm (ContinuousLinearMap.lsmul ℝ ℝ c)

theorem neg (hf : PerTrig L f) : PerTrig L (fun x => -f x) := by
  simpa using hf.const_smul (-1)

theorem sub (hf : PerTrig L f) (hg : PerTrig L g) :
    PerTrig L (fun x => f x - g x) := by
  simp_rw [sub_eq_add_neg]; exact hf.add hg.neg

variable {a b : V d → ℝ}

theorem div_const (ha : PerTrig L a) (c : ℝ) :
    PerTrig L (fun x => a x / c) := by
  simp_rw [div_eq_inv_mul]; exact ha.const_smul _

private theorem cas_mul (k l : Fin d → ℤ) :
    PerTrig L (fun x => perCas L k x * perCas L l x) := by
  simp_rw [perCas_mul]
  exact ((((cas _).add (cas _)).add (cas _)).sub (cas _)).div_const _

theorem mul (ha : PerTrig L a) (hb : PerTrig L b) :
    PerTrig L (fun x => a x * b x) := by
  induction ha with
  | add _ _ h h' => simpa only [add_mul] using h.add h'
  | mode k v =>
    induction hb with
    | add _ _ h h' => simpa only [mul_add] using h.add h'
    | mode l w =>
      simp only [smul_eq_mul, mul_mul_mul_comm _ v _ w]
      exact (cas_mul ..).smul_const _

theorem pow (ha : PerTrig L a) (n : ℕ) : PerTrig L (fun x => a x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ _ ih => simp_rw [pow_succ]; exact ih.mul ha

variable {ι : Type*} {s : Finset ι}

theorem sum {f : ι → V d → E} (hf : ∀ i ∈ s, PerTrig L (f i)) :
    PerTrig L (fun x => ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => add) (const _) hf

theorem char_re (k : Fin d → ℤ) :
    PerTrig L (fun x => (perChar L k x).re) := by
  simp_rw [perChar_re]; exact ((cas _).add (cas _)).div_const _

theorem char_im (k : Fin d → ℤ) :
    PerTrig L (fun x => (perChar L k x).im) := by
  simp_rw [perChar_im]; exact ((cas _).sub (cas _)).div_const _

end PerTrig

/-! ## Approximation -/

private def smooth (L : ℝ) (a : V d → ℝ) (f : V d → E) (x : V d) : E :=
  perAvg L (fun y => a y • f (y + x))

variable (hL : 0 < L)
include hL

private theorem smooth_trig {a : V d → ℝ} (ha : PerTrig L a)
    (hf : Continuous f) (hp : IsPer L f) :
    PerTrig L (smooth L a f) ∧
    ((∀ k, perHartley L f k = 0) → ∀ x, smooth L a f x = 0) := by
  induction ha with
  | @add a b ha hb ih jh =>
    have hint {c : V d → ℝ} (hc : PerTrig L c) (x : V d) :
        IntegrableOn (fun y => c y • f (y + x)) (perBox L) :=
      continuous_integrableOn_perBox
        (hf := (hc.continuous.smul (hf.comp (continuous_id.add continuous_const)))) L
    have e (x) : smooth L (fun y => a y + b y) f x = smooth L a f x + smooth L b f x := by
      simp_rw [smooth, add_smul]; exact perAvg_add (hint ha x) (hint hb x)
    rw [funext e]
    exact ⟨ih.1.add jh.1, fun h x => by simp only [ih.2 h, jh.2 h, add_zero]⟩
  | mode k c =>
    have e (x) : smooth L (fun y => perCas L k y • c) f x =
        c • perHartley L (fun y => f (y + x)) k := by
      simp_rw [smooth, smul_eq_mul, mul_comm _ c, mul_smul, perAvg_smul, perHartley]
    rw [funext e]
    simp_rw [perHartley_comp_add_right hL hf hp]
    constructor
    · exact (((PerTrig.char_re k).smul_const _).sub
        ((PerTrig.char_im k).smul_const _)).const_smul c
    · intro h; simp [h]

open Filter

/-- A trigonometric peak: constant plus sum of cosines. -/
private theorem peak :
    ∃ q : V d → ℝ, PerTrig L q ∧ (∀ x, 0 < q x) ∧
      ∀ x ∈ closure (perBox L), x ≠ 0 → q x < q 0 := by
  let c (i : Fin d) x := (perChar L (Pi.single i 1) x).re
  have lo i x : -1 ≤ c i x := (abs_le.mp
    ((Complex.abs_re_le_norm _).trans_eq (norm_perChar ..))).1
  refine ⟨fun x => 1 + ∑ i, (1 + c i x),
    .add (.const _) (.sum fun _ _ => .add (.const _) (.char_re _)),
    fun x => add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun _ _ => neg_le_iff_add_nonneg'.mp (lo _ _)), ?_⟩
  intro x hx h
  apply add_lt_add_right
  by_contra! h'
  have high i : c i x ≤ c i 0 := by
    simpa [c] using Complex.re_le_norm (perChar L (Pi.single i 1) x)
  have hz : perDist L 0 x ≠ 0 :=
    let he : Set.EqOn (perDist L 0) (‖·‖) (perBox L) := fun _ => perDist_zero_of_mem_perBox
    (he.closure (continuous_perDist ..) continuous_norm hx).trans_ne (norm_ne_zero_iff.mpr h)
  refine hz (perDist_zero_of_perChar hL fun i => ?_)
  have he : c i x = c i 0 := by
    refine (high i).eq_of_not_lt fun ht => h'.not_gt ?_
    exact Finset.sum_lt_sum (fun _ _ => add_le_add le_rfl (high _))
      ⟨i, Finset.mem_univ _, add_lt_add_right ht _⟩
  simp [c] at he
  exact Complex.ext he (Complex.abs_re_eq_norm.mp (by simp [he]))

variable [CompleteSpace E]

private theorem peak_eval (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : V d → ℝ, PerTrig L a ∧ ‖perAvg L (fun x => a x • f x) - f 0‖ ≤ ε := by
  obtain ⟨q, hq, hpos, hmax⟩ := peak (d := d) hL
  have hs := isCompact_closure_perBox (d := d) L
  have hr : ∀ u, IsOpen u → (0 : V d) ∈ u →
      0 < (volume.restrict (perBox L)) (u ∩ closure (perBox L)) := by
    intro u hu hm
    rw [Measure.restrict_apply (hu.measurableSet.inter hs.measurableSet),
      Set.inter_assoc, Set.inter_eq_right.mpr subset_closure]
    exact volume_pos_inter_perBox hL (hu.mem_nhds hm)
  -- Take powers of q, normalized; they give an approximate delta
  -- at zero by Mathlib's peak function lemma.
  have hp :=
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_measure_nhdsWithin_pos
      hs hr hq.continuous.continuousOn hmax (fun x _ => (hpos x).le) (hpos _)
      (subset_closure (zero_mem_perBox hL)) (hf.continuousOn.integrableOn_compact hs)
      hf.continuousWithinAt
  rw [Measure.restrict_restrict hs.measurableSet, Set.inter_eq_right.mpr subset_closure] at hp
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hp ε hε).exists
  rw [dist_eq_norm, integral_perBox_eq hL (fun x => q x ^ n • f x), smul_smul,
    ← perAvg_smul] at hn
  simp_rw [← mul_smul] at hn
  exact ⟨_, (hq.pow n).const_smul _, hn.le⟩

private theorem smooth_near (hf : Continuous f) (hp : IsPer L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, PerTrig L a ∧ ∀ x, ‖smooth L a f x - f x‖ ≤ ε := by
  -- Apply to the function of y with values in C(X,E) given by x ↦ f(y+x).
  let X := closure (perBox (d := d) L)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closure_perBox L)
  let g : C(V d, C(X, E)) :=
    ContinuousMap.curry ⟨fun (y, x) => f (y + x.val),
      hf.comp (continuous_fst.add (continuous_subtype_val.comp continuous_snd))⟩
  obtain ⟨a, ha, h⟩ := peak_eval hL g.continuous hε
  refine ⟨a, ha, fun x => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [← (smooth_trig hL ha hf hp).1.isPer.perShift x k, ← hp.perShift x k]
  let z : X := ⟨_, subset_closure hk⟩
  have hz := (ContinuousMap.norm_coe_le_norm _ z).trans h
  change ‖(ContinuousMap.evalCLM ℝ z (perAvg L _)) - f (0 + z)‖ ≤ ε at hz
  rw [← perAvg_clm, zero_add] at hz
  · exact hz
  · exact continuous_integrableOn_perBox (hf := (ha.continuous.smul g.continuous)) L

/-- Uniform approximation by trigonometric polynomials. -/
theorem exists_perTrig_near (hf : Continuous f) (hp : IsPer L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, PerTrig L p ∧ ∀ x, ‖p x - f x‖ ≤ ε := by
  obtain ⟨a, ha, h⟩ := smooth_near hL hf hp hε
  exact ⟨_, (smooth_trig hL ha hf hp).1, h⟩

theorem eq_zero_of_perHartley (hf : Continuous f) (hp : IsPer L f)
    (hz : ∀ k, perHartley L f k = 0) : f = 0 := by
  funext x
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a, ha, h⟩ := smooth_near hL hf hp hε
  simpa [(smooth_trig hL ha hf hp).2 hz] using h x

theorem eq_of_perHartley (hf : Continuous f) (hg : Continuous g)
    (hpf : IsPer L f) (hpg : IsPer L g)
    (h : ∀ k, perHartley L f k = perHartley L g k) : f = g :=
  sub_eq_zero.mp (eq_zero_of_perHartley hL (hf.sub hg) (hpf.sub hpg) fun k =>
    (perHartley_sub L hf hg k).trans (sub_eq_zero.mpr (h k)))

end RectangularTorus

end

end OAI.Analysis.Fourier
