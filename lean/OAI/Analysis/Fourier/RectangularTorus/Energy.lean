module

public import OAI.Analysis.Fourier.RectangularTorus.Series
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Periodic energy

* Inequalities for `perL2` and homogeneous Sobolev energies `perHd`.
* Parseval identities `hasSum_perL2` and `hasSum_perHd`.
* Quantitative Sobolev inequality `norm_iteratedFDeriv_le_perHd`.

The measure is unnormalized. As usual the integral can default to zero; applications
come with sufficient regularity.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open _root_.MeasureTheory Filter Topology
open scoped FastNormed FastVector

variable {d : ℕ}

/-! ## L² -/

section

variable (L : ℝ) {ι E F G 𝕜 : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f g : V d → E} {u : V d → F} {C : ℝ}

theorem memLp_perBox_of_continuous (p) (hf : Continuous f) :
    MemLp f p (volume.restrict (perBox L)) := by
  obtain ⟨C, hC⟩ := (isCompact_closure_perBox L).exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  exact (ae_restrict_mem (measurableSet_perBox L)).mono fun x hx => hC x (subset_closure hx)

theorem perL2_nonneg (f : V d → E) : 0 ≤ perL2 L f := Real.sqrt_nonneg _

theorem perL2_sq (f : V d → E) :
    perL2 L f ^ 2 = ∫ x in perBox L, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

@[simp] theorem perL2_zero : perL2 L (0 : V d → E) = 0 := by simp [perL2]

@[simp] theorem perL2_norm (f : V d → E) : perL2 L (‖f ·‖) = perL2 L f := by simp [perL2]

@[simp] theorem perL2_neg (f : V d → E) : perL2 L (-f) = perL2 L f := by simp [perL2]

theorem perL2_smul [NormedSpace 𝕜 E] (c : 𝕜) (f : V d → E) :
    perL2 L (c • f) = ‖c‖ * perL2 L f := by
  simp [perL2, norm_smul, mul_pow, integral_const_mul, Real.sqrt_mul]

theorem perL2_mono (hu : Continuous u) (h : ∀ x ∈ perBox L, ‖f x‖ ≤ ‖u x‖) :
    perL2 L f ≤ perL2 L u := by
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (.of_forall fun _ => sq_nonneg _) (continuous_integrableOn_perBox (hf := (hu.norm.pow 2)) L) ?_)
  exact (ae_restrict_mem (measurableSet_perBox L)).mono fun x hx =>
    pow_le_pow_left₀ (norm_nonneg _) (h x hx) _

theorem perL2_const {L : ℝ} (hL : 0 < L) (c : E) :
    perL2 L (fun _ : V d => c) = ‖c‖ * Real.sqrt (L ^ d) := by
  rw [perL2, setIntegral_const, real_volume_perBox hL, smul_eq_mul, mul_comm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem perL2_le_const {L : ℝ} (hL : 0 < L) (h : ∀ x ∈ perBox L, ‖f x‖ ≤ C) :
    perL2 L f ≤ C * Real.sqrt (L ^ d) := by
  have hc := Real.norm_of_nonneg ((norm_nonneg _).trans (h 0 (zero_mem_perBox hL)))
  rw [← hc, ← perL2_const hL]
  exact perL2_mono L continuous_const fun x hx => (h x hx).trans_eq hc.symm

theorem integral_mul_le_perL2 (hf : Continuous f) (hu : Continuous u) :
    (∫ x in perBox L, ‖f x‖ * ‖u x‖) ≤ perL2 L f * perL2 L u := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_perBox_of_continuous (hf := hf.norm) L _) (memLp_perBox_of_continuous (hf := hu.norm) L _)
  simpa [perL2, Real.sqrt_eq_rpow] using h

theorem norm_integral_le_perL2_mul [NormedSpace ℝ G] {v : V d → G}
    (hf : Continuous f) (hu : Continuous u)
    (h : ∀ x ∈ perBox L, ‖v x‖ ≤ ‖f x‖ * ‖u x‖) :
    ‖∫ x in perBox L, v x‖ ≤ perL2 L f * perL2 L u :=
  (norm_integral_le_of_norm_le (continuous_integrableOn_perBox (hf := (hf.norm.mul hu.norm)) L)
    ((ae_restrict_mem (measurableSet_perBox L)).mono h)).trans (integral_mul_le_perL2 L hf hu)

theorem perL2_eq_lpNorm (hf : Continuous f) :
    perL2 L f = lpNorm f 2 (volume.restrict (perBox L)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf.aestronglyMeasurable]
  simp [perL2, Real.sqrt_eq_rpow]

theorem perL2_add_le (hf : Continuous f) (hg : Continuous g) :
    perL2 L (f + g) ≤ perL2 L f + perL2 L g := by
  rw [perL2_eq_lpNorm L (show Continuous (f + g) from hf.add hg),
    perL2_eq_lpNorm L hf, perL2_eq_lpNorm L hg]
  exact lpNorm_add_le (memLp_perBox_of_continuous (hf := hf) L _) (by norm_num)

theorem perL2_sub_le (hf : Continuous f) (hg : Continuous g) :
    perL2 L (f - g) ≤ perL2 L f + perL2 L g := by
  rw [sub_eq_add_neg, ← perL2_neg L g]
  exact perL2_add_le L hf hg.neg

theorem perL2_sum_le {s : Finset ι} {f : ι → V d → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    perL2 L (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, perL2 L (f i) := by
  rw [perL2_eq_lpNorm L (continuous_finsetSum s hf)]
  simp_rw [← Finset.sum_apply]
  refine (lpNorm_sum_le (fun i hi => memLp_perBox_of_continuous (hf := (hf i hi)) L 2)
    (by norm_num)).trans_eq ?_
  exact Finset.sum_congr rfl fun i hi => (perL2_eq_lpNorm L (hf i hi)).symm

end

theorem perL2_eq_zero {L : ℝ} (hL : 0 < L) {E : Type*} [NormedAddCommGroup E]
    {f : V d → E} (hf : Continuous f) (hp : IsPer L f) :
    perL2 L f = 0 ↔ f = 0 := by
  refine ⟨fun h => funext fun x => ?_, fun e => by rw [e, perL2_zero]⟩
  change f x = 0
  by_contra hx
  have hpos := perAvg_pos hL (hf.norm.pow 2) (hp.comp (fun v => ‖v‖ ^ 2))
    (fun _ => sq_nonneg _) (pow_pos (norm_pos_iff.mpr hx) 2)
  change 0 < _ * (∫ y in perBox L, ‖f y‖ ^ 2) at hpos
  rw [← perL2_sq, h] at hpos
  simp at hpos

/-! ## Derivative energies -/

section

variable (L : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V d → E}

/-- Homogeneous Sobolev seminorm of order k. Derivatives count with multiplicity
(e.g., both ∂₁∂₂ and ∂₂∂₁). -/
def perHd : ℕ → (V d → E) → ℝ
  | 0, f => perL2 L f
  | k+1, f => √(∑ i, perHd k (partialDeriv i f) ^ 2)

@[simp] theorem perHd_zero (f : V d → E) : perHd L 0 f = perL2 L f := by rw [perHd]

theorem perHd_nonneg (k : ℕ) (f : V d → E) : 0 ≤ perHd L k f := by
  cases k <;> rw [perHd] <;> exact Real.sqrt_nonneg _

theorem perHd_succ_sq (k : ℕ) (f : V d → E) :
    perHd L (k+1) f ^ 2 = ∑ i, perHd L k (partialDeriv i f) ^ 2 := by
  rw [perHd, Real.sq_sqrt (by positivity)]

theorem perHd_le_of_iteratedPartialDeriv {C : ℝ} (hC : 0 ≤ C) {k : ℕ}
    (h : ∀ is, List.length is = k → perL2 L (iteratedPartialDeriv is f) ≤ C) :
    perHd L k f ≤ √(d ^ k) * C := by
  induction k generalizing f with
  | zero => simpa using h [] rfl
  | succ k ih =>
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [perHd_succ_sq, mul_pow, Real.sq_sqrt (by positivity), pow_succ', mul_assoc]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => pow_le_pow_left₀ (perHd_nonneg ..)
      (ih fun is hi => ?_) _).trans_eq ?_
    · simpa [iteratedPartialDeriv_append, iteratedPartialDeriv_cons] using h
        (is ++ [i]) (by simp [hi])
    · simp [mul_pow]

end

/-! ## Parseval -/

section

variable {L : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : V d → E}

theorem perL2_sub_sq (L : ℝ) (hf : Continuous f) (hg : Continuous g) :
    perL2 L (f - g) ^ 2 = perL2 L f ^ 2 - 2 * (∫ x in perBox L, inner ℝ (f x) (g x))
      + perL2 L g ^ 2 := by
  simp_rw [perL2_sq, Pi.sub_apply, norm_sub_sq_real]
  have ia := continuous_integrableOn_perBox (hf := (hf.norm.pow 2)) L
  have ib := continuous_integrableOn_perBox (hf := (hg.norm.pow 2)) L
  have ic := (continuous_integrableOn_perBox (hf := (hf.inner (𝕜 := ℝ) hg)) L).const_mul 2
  rw [← integral_const_mul]
  exact (integral_add (ia.sub ic) ib).trans (congrArg (· + _) (integral_sub ia ic))

/-- Projection to any finite set of Hartley modes. -/
private def proj (L : ℝ) (s : Finset (Fin d → ℤ)) (f : V d → E) (x : V d) :=
  ∑ k ∈ s, perCas L k x • perHartley L f k

variable [CompleteSpace E] (hL : 0 < L) (s : Finset (Fin d → ℤ))
include hL

private theorem eventual_proj (hf : PerTrig L f) :
    ∀ᶠ s in atTop, proj L s f = f := by
  induction hf with
  | mode k v =>
    filter_upwards [eventually_finset_mem_atTop k] with s hs
    funext
    simp [proj, perHartley_mode hL, smul_ite, hs]
  | @add f g hf hg h₁ h₂ =>
    filter_upwards [h₁, h₂] with s h₁ h₂
    funext x
    simp only [proj, perHartley_add _ hf.continuous hg.continuous, smul_add,
      Finset.sum_add_distrib]
    rw [← proj, ← proj, h₁, h₂]

open scoped RealInnerProductSpace

private theorem pair_proj (hf : Continuous f) (g : V d → E) :
    (∫ x in perBox L, ⟪f x, proj L s g x⟫) =
      ∑ k ∈ s, L ^ d * ⟪perHartley L f k, perHartley L g k⟫ := by
  simp_rw [proj, inner_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_perBox_eq hL, smul_eq_mul]
    simp_rw [real_inner_smul_right]
    exact congrArg _ (perHartley_clm L ((innerSL ℝ).flip (perHartley L g k)) hf k)
  · exact fun i _ =>
      continuous_integrableOn_perBox
        (hf := (hf.inner ((continuous_perCas L i).smul continuous_const))) L

private theorem deficit (hf : Continuous f) :
    perL2 L (f - proj L s f) ^ 2 = perL2 L f ^ 2 -
      ∑ k ∈ s, (√(L ^ d) * ‖perHartley L f k‖) ^ 2 := by
  have hp : PerTrig L (proj L s f) := .sum fun _ _ => .mode ..
  have e : perL2 L (proj L s f) ^ 2 = ∫ x in perBox L, ⟪f x, proj L s f x⟫ := by
    simp_rw [perL2_sq, ← real_inner_self_eq_norm_sq]
    rw [pair_proj hL s hp.continuous, pair_proj hL s hf]
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold proj
    rw [perHartley_mode_sum hL, ite_eq_left hk]
  rw [perL2_sub_sq L hf hp.continuous, e, pair_proj hL s hf]
  simp_rw [mul_pow, Real.sq_sqrt (pow_nonneg hL.le d), real_inner_self_eq_norm_sq]
  ring

private theorem tendsto_residual (hf : Continuous f) (hp : IsPer L f) :
    Tendsto (fun t => perL2 L (f - proj L t f)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (perL2_nonneg ..), ?_⟩
  intro ε hε
  have hv : 0 < √(L ^ d) := by positivity
  obtain ⟨g, hg, hb⟩ := exists_perTrig_near hL hf hp (div_pos (half_pos hε) hv)
  have hs : perL2 L (f - g) < ε := by
    refine lt_of_le_of_lt (perL2_le_const hL fun x _ =>
      (norm_sub_rev (f x) _).trans_le (hb x)) ?_
    rw [div_mul_cancel₀ _ hv.ne']
    exact half_lt_self hε
  filter_upwards [eventual_proj hL hg] with t ht
  -- The residual for f − g is now also the residual for f.
  have e : proj L t (f - g) = proj L t f - proj L t g := by
    funext x
    simp only [Pi.sub_def, proj, perHartley_sub L hf hg.continuous, smul_sub,
      Finset.sum_sub_distrib]
  rw [ht] at e
  refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (perL2_nonneg ..)) hs
  rw [← sub_sub_sub_cancel_right f (proj L t f) g, ← e,
    deficit hL t (hf.sub hg.continuous)]
  exact sub_le_self _ (by positivity)

/-- Parseval for `perHartley`, with the volume factor `L^d` split as `(√(L^d))²`. -/
theorem hasSum_perL2 (hf : Continuous f) (hp : IsPer L f) :
    HasSum (fun k => (√(L ^ d) * ‖perHartley L f k‖) ^ 2) (perL2 L f ^ 2) := by
  have h := tendsto_const_nhds (x := perL2 L f ^ 2) |>.sub ((tendsto_residual hL hf hp).pow 2)
  change Tendsto _ atTop _
  simpa [deficit hL _ hf] using h

variable {j : ℕ}

/-- Parseval for the square of `perHd`. Taking ∂ᵢ sends a coefficient to the
opposite frequency and multiplies its norm by `|ξᵢ|`. Summing squares over i
introduces `‖ξ‖²`. -/
theorem hasSum_perHd (hf : ContDiff ℝ j f) (hp : IsPer L f) :
    HasSum (fun k => (√(L ^ d) * ‖perFreq L k‖ ^ j * ‖perHartley L f k‖) ^ 2)
      (perHd L j f ^ 2) := by
  induction j generalizing f with
  | zero => simpa using hasSum_perL2 hL hf.continuous hp
  | succ j ih =>
    rw [perHd_succ_sq]
    have hs i := ih (contDiff_partialDeriv hf i (by simp)) (hp.partialDeriv i)
    have hs' := hasSum_sum (s := Finset.univ) fun i _ => hs i
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    refine ((Equiv.neg _).hasSum_iff.mpr hs').congr_fun fun k => ?_
    simp only [Function.comp_apply, show Equiv.neg _ k =
      -k from rfl, perHartley_partialDeriv hL h1 hp,
      perFreq_neg, norm_neg, neg_neg, norm_smul, PiLp.neg_apply]
    rw [pow_succ, ← mul_assoc]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq]
    ring

end

/-! ## Sobolev inequality

To gain ℓ¹ control of the series (with derivative weight `‖ξ‖ʲ`), insert the
square-summable weight `perWeight` and use Parseval, costing the homogeneous
norm of order j. For high frequencies it costs s extra derivatives (to pay for
the reciprocal of the weight), with a scale factor.
-/

variable {j s : ℕ} {L R : ℝ} (hL : 0 < L) (hR : 1 ≤ R) (hs : d < 2 * s)
include hL hR hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : V d → E}

theorem sum_weight_perHartley (hf : ContDiff ℝ j f) (hp : IsPer L f)
    (t : Finset (Fin d → ℤ)) :
    ∑ k ∈ t, perWeight R s k * (‖perFreq L k‖ ^ j * ‖perHartley L f k‖) ≤
      (√(2 * (5 * R) ^ d) / √(L ^ d)) * perHd L j f := by
  have h := hasSum_perHd hL hf hp
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), Finset.mul_sum]
  simp_rw [mul_left_comm (√(L ^ d)) (perWeight R s _), ← mul_assoc (√(L ^ d))]
  refine (Real.sum_mul_le_sqrt_mul_sqrt ..).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · simpa [perWeight, ← pow_mul, mul_comm 2 s] using sum_perWeight_le hs hR t
  · rw [← Real.sqrt_sq (perHd_nonneg ..), ← h.tsum_eq]
    exact Real.sqrt_le_sqrt (h.summable.sum_le_tsum _ fun _ _ => sq_nonneg _)

/-- Sobolev inequality with loss of s > d/2 derivatives. R ≥ 1 is a cutoff
scale in mode numbers; taking it equal to L for L ≥ 1 costs no growth in the
torus side length. -/
theorem norm_iteratedFDeriv_le_perHd (hf : ContDiff ℝ (j + s : ℕ) f) (hp : IsPer L f)
    (x : V d) :
    ‖iteratedFDeriv ℝ j f x‖ ≤
      2 * (√(2 * (5 * R) ^ d) / √(L ^ d)) * (perHd L j f + (L / R) ^ s * perHd L (j + s) f) := by
  rw [mul_assoc]
  refine norm_iteratedFDeriv_le_perHartley hL hf.continuous hp j (fun t => ?_) x
  have hpos := zero_lt_one.trans_le hR
  have hf' : ContDiff ℝ j f := hf.of_le (Nat.cast_le.mpr (Nat.le_add_right ..))
  rw [mul_add, mul_left_comm _ ((L / R) ^ s)]
  refine le_trans ?_ (add_le_add (sum_weight_perHartley hL hR hs hf' hp t)
    (mul_le_mul_of_nonneg_left (sum_weight_perHartley hL hR hs hf hp t) (by positivity)))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have := (perWeight_mem hpos s k).1
  rcases le_total ‖k‖ R with hk | hk
  · apply le_add_of_le_of_nonneg _ (by positivity)
    simp [perWeight, max_eq_left hk, hpos.ne']
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_left_comm]
    refine le_perWeight_tail hL hpos hk (by positivity) ?_
    rw [← mul_assoc, ← pow_add, add_comm]

end RectangularTorus

end

end OAI.Analysis.Fourier
