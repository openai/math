module

public import OAI.NumberTheory.Langlands.SquareChain
public import OAI.NumberTheory.Langlands.Gaussian.Marginal

/-!
# Subgaussian chain implies Gaussian

A single global subgaussian bound on the MGF at the base propagates along
square roots and implies the dyadic tail condition. Consequences include
Gaussianity of a pair under roots from Gaussianity of marginals, and a
special case of the Gaussian factor theorem when a factor is itself in an
iterated-root chain.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.Langlands


namespace Gaussian

lemma mean_of_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ∂μ = 0 := by
  have hmin : IsLocalMax (fun t ↦ mgf X μ t - Real.exp (c * t ^ 2 / 2)) 0 :=
    Eventually.of_forall fun t ↦ by
      simpa using h.mgf_le t
  have hd := hasDerivAt_mgf (show (0 : ℝ) ∈ interior (integrableExpSet X μ) by
    simp [h.integrableExpSet_eq_univ])
  have hg := (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (c : ℝ)).div_const 2
  simpa using hmin.hasDerivAt_eq_zero (hd.sub hg.exp)

lemma centered_of_subgaussian {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF id c μ) : IsCenteredL2 μ where
  prob := inferInstance
  integrable_sq := by
    have hi : MemLp id 2 μ := by simpa using h.memLp 2
    exact hi.integrable_sq
  mean := mean_of_subgaussian h

private lemma bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    s * t ^ 3 * (max (|x| - s) 0) ^ 2 ≤
      6 * (Real.exp (t * x) + Real.exp (-t * x)) := by
  rcases le_total |x| s with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide), mul_zero]
    positivity
  rw [max_eq_left (sub_nonneg.mpr h)]
  calc
    _ ≤ |x| * t ^ 3 * |x| ^ 2 := by
      have := sub_nonneg.mpr h
      gcongr
      exact sub_le_self _ hs.le
    _ = (t * |x|) ^ 3 := by ring
    _ ≤ 6 * Real.exp (t * |x|) := by
      have := Real.pow_div_factorial_le_exp _ (mul_nonneg ht.le (abs_nonneg x)) 3
      norm_num [Nat.factorial] at this
      linarith
    _ ≤ _ := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.exp_pos (-t * x)]
      · rw [abs_of_nonpos hx, mul_neg, neg_mul]
        linarith [Real.exp_pos (t * x)]

lemma tail_le_of_subgaussian {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF id c μ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s * t ^ 3 * excTail μ s ^ 2 ≤ 12 * Real.exp (c * t ^ 2 / 2) := by
  rw [excTail_sq, ← integral_const_mul]
  calc
    _ ≤ ∫ x, 6 * (Real.exp (t * id x) + Real.exp (-t * id x)) ∂μ :=
      integral_mono ((integrable_excTail (centered_of_subgaussian h).memLp s).const_mul _)
        (((h.integrable_exp_mul t).add (h.integrable_exp_mul (-t))).const_mul _)
        (bound hs ht)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (h.integrable_exp_mul _) (h.integrable_exp_mul _)]
      change 6 * (mgf id μ t + mgf id μ (-t)) ≤ _
      have := h.mgf_le (-t)
      rw [neg_sq] at this
      linarith [h.mgf_le t]

end Gaussian

lemma DyadicTail.of_subgaussian {μ : ℕ → Measure ℝ} (hp : ∀ n, IsProbabilityMeasure (μ n))
    (c : ℝ≥0) (h : ∀ n, HasSubgaussianMGF id (c / 2 ^ n) (μ n)) :
    DyadicTail μ := by
  refine DyadicTail.iff_sq.mpr (fun s hs ↦ ?_)
  have ht : Tendsto (fun n : ℕ ↦ 12 * Real.exp (c / 2) / (s * √(2 ^ n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).const_mul_atTop hs)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) ht
  rw [le_div_iff₀ (by positivity)]
  have hi := Gaussian.tail_le_of_subgaussian (h n) hs
    (show 0 < √(2 ^ n) by positivity)
  push_cast at hi
  rw [pow_succ _ 2, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)] at hi
  exact le_trans (le_of_eq (by ring)) hi

lemma DyadicTail.gaussian {v : ℕ → ℝ≥0} (c : ℝ≥0) (h : ∀ n, v n ≤ c / 2 ^ n) :
    DyadicTail (fun n ↦ gaussianReal 0 (v n)) := by
  refine .of_subgaussian (fun _ ↦ inferInstance) c (fun n ↦ ?_)
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  dsimp only
  rw [zero_mul, zero_add]
  gcongr
  exact h n

namespace SquareChain

open MeasureTheory.Langlands

variable {μ : ℕ → Measure ℝ}

lemma subgaussian_root (h : SquareChain μ) (hp : ∀ n, IsProbabilityMeasure (μ n))
    {c : ℝ≥0} (hg : HasSubgaussianMGF id c (μ 0)) (n : ℕ) :
    HasSubgaussianMGF id (c / 2 ^ n) (μ n) where
  integrable_exp_mul t := by
    rw [← mgf_pos_iff]
    have he := mgf_pos (hg.integrable_exp_mul t)
    rw [← h.mgf_pow hp n] at he
    exact lt_of_le_of_ne mgf_nonneg (by
      intro h0
      rw [← h0, zero_pow (by positivity)] at he
      exact lt_irrefl _ he)
  mgf_le t := by
    refine le_of_pow_le_pow_left₀ (show (2 : ℕ) ^ n ≠ 0 by positivity) (by positivity) ?_
    rw [h.mgf_pow hp, ← Real.exp_nat_mul]
    push_cast
    exact (hg.mgf_le t).trans_eq (by congr 1; field_simp)

lemma gaussian_of_subgaussian (h : SquareChain μ) (hp : ∀ n, IsProbabilityMeasure (μ n))
    {c : ℝ≥0} (hg : HasSubgaussianMGF id c (μ 0)) :
    ∀ n, IsGaussian (μ n) := by
  refine h.gaussian_of_tail
    (fun n ↦ Gaussian.centered_of_subgaussian (h.subgaussian_root hp hg n))
    (DyadicTail.of_subgaussian hp c (h.subgaussian_root hp hg))

/-- Gaussianity of a pair along square roots, from centered Gaussian marginals
at level zero. -/
lemma isGaussian_pair {ρ : ℕ → Measure (ℝ × ℝ)} (h : SquareChain ρ)
    (hp : ∀ n, IsProbabilityMeasure (ρ n)) {v w : ℝ≥0}
    (hx : (ρ 0).map Prod.fst = gaussianReal 0 v) (hy : (ρ 0).map Prod.snd = gaussianReal 0 w)
    (n : ℕ) : IsGaussian (ρ n) := by
  refine Gaussian.of_pair fun a b ↦ ?_
  let L := a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : SquareChain (fun k ↦ (ρ k).map L) := by
    intro k
    dsimp only
    have := hp (k + 1)
    rw [convOrZero_eq_conv, h.conv_eq k]
    exact Measure.map_conv_continuousLinearMap L
  have hg := ((Gaussian.hasSubgaussianMGF ⟨measurable_fst.aemeasurable, hx⟩).const_mul a).add
    ((Gaussian.hasSubgaussianMGF ⟨measurable_snd.aemeasurable, hy⟩).const_mul b)
  exact hs.gaussian_of_subgaussian
    (fun k ↦ (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance)
    ((HasSubgaussianMGF.id_map_iff (by fun_prop)).mpr hg) n

end SquareChain

namespace Gaussian

/-- Subgaussianity passes to a convolution factor when the other factor is
centered. -/
lemma subgaussian_factor {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : IsCenteredL2 ν) {c : ℝ≥0} (hg : HasSubgaussianMGF id c (μ ∗ ν)) :
    HasSubgaussianMGF id c μ := by
  have := hn.prob
  have hp (t : ℝ) : 0 < mgf id μ t * mgf id ν t := by
    rw [← mgf_conv]
    exact mgf_pos (hg.integrable_exp_mul _)
  refine ⟨fun t ↦ mgf_pos_iff.mp (pos_of_mul_pos_left (hp t) mgf_nonneg), fun t ↦ ?_⟩
  have hb : 1 ≤ mgf id ν t := by
    calc
      _ = ∫ x, t * id x + 1 ∂ν := by
        rw [integral_add (hn.integrable.const_mul _) (integrable_const _),
          integral_const_mul, integral_const]
        simp [hn.mean]
      _ ≤ _ :=
        integral_mono ((hn.integrable.const_mul t).add (integrable_const _))
          (mgf_pos_iff.mp (pos_of_mul_pos_right (hp t) mgf_nonneg)) (fun _ ↦ Real.add_one_le_exp _)
  refine le_trans ?_ (hg.mgf_le t)
  rw [mgf_conv]
  exact le_mul_of_one_le_right mgf_nonneg hb

end Gaussian

/-- Special Gaussian factor theorem, sufficient for factors that have their
own dyadic chain. -/
lemma SquareChain.gaussian_factor {μ : ℕ → Measure ℝ} (h : SquareChain μ)
    (hm : ∀ n, IsCenteredL2 (μ n)) {ν : Measure ℝ}
    (hn : IsCenteredL2 ν) (hg : IsGaussian (μ 0 ∗ ν)) (n : ℕ) :
    IsGaussian (μ n) := by
  have := (hm 0).prob
  exact h.gaussian_of_subgaussian (fun i ↦ (hm i).prob)
    (Gaussian.subgaussian_factor hn (Gaussian.hasSubgaussianMGF
      ⟨aemeasurable_id, Measure.map_id.trans (((hm 0).conv hn).eq_gaussian hg)⟩)) n

end OAI.NumberTheory.Langlands
