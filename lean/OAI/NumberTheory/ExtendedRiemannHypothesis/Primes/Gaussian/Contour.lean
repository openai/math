module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Bounds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

/-!
# Shift over a fixed finite rectangle

Uses `Rectangle.residues`. The only global bound on the
meromorphic input we use is on the line at 2, automatic from
absolute convergence there. On the compact rectangle boundary a
bound is also automatic, because we use pole-free edges.

The rectangle is chosen separately (common across a finite family
of prime weights). It does not vary with logarithmic scale `T`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- The rectangle with left edge at `a`, right at 2, height from
`-H` to `H`. `S` includes all poles there with nonzero residue; we
also allow dummy points of zero residue. -/
structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))

open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)

variable {F r : ℂ → ℂ} {S : Finset ℂ} {δ c a H T t : ℝ}

private lemma GoodBox.eval (B : GoodBox F r S δ c a H) (v t : ℝ) :
    boundaryIntegral (fun z => F z * kernel v t z) a 2 (-H) H = ∑ z ∈ S, r z * kernel v t z := by
  apply residues
  · intro z hz
    exact Complex.mem_reProdIm.mpr (B.interior z hz)
  · intro z hz
    have hm := Complex.mem_reProdIm.mp hz.1
    rw [uIcc_of_le B.width.le, uIcc_of_le (by linarith [B.pos] : -H ≤ H)] at hm
    exact ((B.regular z hm.1 hm.2 hz.2).mul (differentiable_kernel _ _ z)).differentiableWithinAt
  · intro z hz
    refine ((B.residue z hz).mul
      ((differentiable_kernel _ _ z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact Eventually.of_forall fun s => mul_right_comm (F s) _ _

private lemma edge {p q : ℝ} (hpq : p ≤ q) (z : ℝ → ℂ) (d : ℂ)
    (hz : Continuous z)
    (hF : ∀ x ∈ Icc p q, DifferentiableAt ℂ F (z x))
    (hk : ∀ T t : ℝ, Window δ c T t → ∀ x ∈ Icc p q,
      ‖kernel (c * T) t (z x)‖ ≤ err δ T) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∫ x in p..q, F (z x) * kernel (c * T) t (z x)) / d‖ ≤ C * err δ T := by
  have hc : ContinuousOn (fun x => F (z x)) (Icc p q) :=
    fun x hx => ((hF x hx).continuousAt.comp hz.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M * |q - p| / ‖d‖, fun T t ht => ?_⟩
  rw [norm_div, div_mul_eq_mul_div, mul_right_comm M]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hpq] at hx
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  exact mul_le_mul (hM x hx') (hk T t ht x hx') (norm_nonneg _)
    ((norm_nonneg _).trans (hM x hx'))

private lemma GoodBox.bound_verticalEdge (B : GoodBox F r S δ c a H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖verticalEdge (fun z => F z * kernel (c * T) t z) a (-H) H‖ ≤ C * err δ T := by
  refine edge (by linarith [B.pos] : -H ≤ H) (xy a) _ (by unfold xy; fun_prop) ?_ ?_
  · intro y hy
    apply B.regular _ (by simp [B.width.le]) (by simpa)
    intro h
    simpa using (B.interior _ h).1.1
  · intro T t ht y _
    exact ht.left (by simpa using B.left)

private lemma GoodBox.bound_horizontalEdge (B : GoodBox F r S δ c a H) {y : ℝ} (hy : |y| = H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖horizontalEdge (fun z => F z * kernel (c * T) t z) y a 2‖ ≤ C * err δ T := by
  refine edge B.width.le (fun x => xy x y) _ (by unfold xy; fun_prop) ?_ ?_
  · intro x hx
    apply B.regular _ (by simpa) (by simpa using abs_le.mp hy.le)
    intro h
    exact hy.not_lt (abs_lt.mpr (by simpa using (B.interior _ h).2))
  · intro T t ht x hx
    refine (ht.high ?_ ?_).trans (mul_le_of_le_one_right (err_nonneg _ _) ?_)
    · simpa using (show x ∈ Icc (1 / 2) 2 from ⟨B.left.1.trans hx.1, hx.2⟩)
    · rw [xy_im, ← sq_abs, hy]
      exact B.high
    · rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

variable {w : Nat.Primes → ℝ}

private lemma AtTwo.bound_tails (h : AtTwo F w) (hp : 0 < H) (hH : 32 ≤ c * H ^ 2) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖vertical (fun z => F z * kernel (c * T) t z) -
        verticalEdge (fun z => F z * kernel (c * T) t z) 2 (-H) H‖ ≤ C * err δ T := by
  refine ⟨(∫ y in (Ioc (-H) H)ᶜ, massTwo w * Real.exp (-(1 / 2) * y ^ 2)) /
    ‖(2 * π : ℂ)‖, fun T t ht => ?_⟩
  unfold vertical verticalEdge xy
  simp only [Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -H) (b := H))
      (h.integrable_vertical ht.var_pos t),
    ← sub_div, add_sub_cancel_left, norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ?_).const_mul _).mul_const _).restrict ?_
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy' : H ≤ |y| := le_of_not_gt (fun hlt =>
      hy (Ioo_subset_Ioc_self (abs_lt.mp hlt)))
    rw [norm_mul, mul_right_comm, mul_assoc]
    refine mul_le_mul (h.bound (by simp)) ?_ (norm_nonneg _) (massTwo_nonneg w)
    have hi : 32 ≤ c * y ^ 2 := hH.trans <|
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hp.le hy' 2) ht.cpos.le
    simpa using ht.high (z := 2 + y * I) (by norm_num) (by simpa)

/-- Finite-height contour shift. -/
lemma GoodBox.shift (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∑ z ∈ S, r z * kernel (c * T) t z) -
        vertical (fun z => F z * kernel (c * T) t z)‖ ≤ C * err δ T := by
  obtain ⟨L, hL⟩ := B.bound_verticalEdge
  obtain ⟨P, hP⟩ := B.bound_horizontalEdge (abs_of_pos B.pos)
  obtain ⟨N, hN⟩ := B.bound_horizontalEdge ((abs_neg H).trans (abs_of_pos B.pos))
  obtain ⟨R, hR⟩ := h.bound_tails (δ := δ) B.pos B.high
  refine ⟨(R + L) + (N + P), fun T t ht => ?_⟩
  rw [← B.eval, boundaryIntegral, add_sub_right_comm, sub_right_comm, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ (hL T t ht)))
    ((norm_sub_le _ _).trans (add_le_add (hN T t ht) (hP T t ht))))
  rw [norm_sub_rev]
  exact hR T t ht

/-- Pure Gaussian explicit formula, lower bound, allowing truncation
to any finite prime set containing the narrow log window. -/
lemma GoodBox.lower (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t → ∀ s : Finset Nat.Primes,
      (∀ p ∉ s, δ * T / 20000 ≤ |Real.log p.val - t|) →
      ∑ z ∈ S, (r z * kernel (c * T) t z).re ≤
        (∑ p ∈ s, w p * density (c * T) (Real.log p.val - t)) + C * err δ T := by
  obtain ⟨C, hC⟩ := B.shift h
  refine ⟨massTwo w + C, fun T t ht s hs => ?_⟩
  have hreal := (Complex.re_le_norm _).trans (hC T t ht)
  rw [Complex.sub_re, Complex.re_sum, sub_le_iff_le_add'] at hreal
  rw [add_mul, ← add_assoc]
  exact hreal.trans (add_le_add_left (h.vertical_le ht.var_pos (err_nonneg _ _) s
    (fun p hp => ht.density_tail _ (hs p hp))) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
