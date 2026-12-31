module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Local Sobolev estimate

For smooth fields on an n-dimensional box. Using a full n derivatives for
the point evaluation bound makes this elementary: iterate the corresponding
one-dimensional estimate, tracking the constants explicitly. Uniform for
all boxes with side lengths bounded from below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {δ : ℝ}

section
variable
  {a b x y : ℝ} {f : ℝ → F}

lemma enorm_sub (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ₑ ≤ ∫⁻ t in Icc a b, ‖deriv f t‖ₑ := by
  wlog hyx : y ≤ x generalizing x y
  · rw [enorm_sub_rev]
    exact this hy hx (le_of_not_ge hyx)
  have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
  exact (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hf.mono hsub) hyx).trans
    (lintegral_mono_set hsub)

lemma enorm_sq_two_mul (a b : ℝ) :
    ‖2 * a * b‖ₑ ≤ ‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 := by
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg a), ← ENNReal.ofReal_pow (norm_nonneg b),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa [norm_mul] using two_mul_le_add_sq ‖a‖ ‖b‖

lemma line_bound (hδ : 0 < δ) (hab : δ ≤ b - a)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t) (hx : x ∈ Icc a b) :
    ‖f x‖ₑ ^ 2 ≤ (1 + (ENNReal.ofReal δ)⁻¹) *
      ∫⁻ t in Icc a b, ‖f t‖ₑ ^ 2 + ‖deriv f t‖ₑ ^ 2 := by
  -- Test against a norming functional at x; apply FTC to the square
  -- between x and a point where that square attains its minimum.
  obtain ⟨L, hL, hLx⟩ := exists_dual_vector'' ℝ (f x)
  change L (f x) = ‖f x‖ at hLx
  let g : ℝ → ℝ := (L ∘ f) ^ 2
  have hfon : ContDiffOn ℝ 1 f (Icc a b) :=
    fun t ht => (hf t ht).contDiffWithinAt
  have hg : ContDiffOn ℝ 1 g (Icc a b) :=
    (L.contDiff.comp_contDiffOn hfon).pow 2
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hg.continuousOn.norm
  have hsq (z : F) : ‖L z‖ₑ ^ 2 ≤ ‖z‖ₑ ^ 2 := by
    have h : ‖L z‖ ≤ ‖z‖ := (L.le_of_opNorm_le hL z).trans_eq (one_mul _)
    exact pow_le_pow_left' (enorm_le_iff_norm_le.mpr h) 2
  have he : ‖g x‖ₑ = ‖f x‖ₑ ^ 2 := by
    rw [show g x = (L (f x)) ^ 2 from rfl, enorm_pow, hLx, enorm_norm]
  rw [← he, ← sub_add_cancel (g x) (g y), add_mul, one_mul]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (enorm_sub hg hx hy).trans
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have hd := L.hasFDerivAt.comp_hasDerivAt t ((hf t ht).differentiableAt one_ne_zero).hasDerivAt
    have hdg : deriv g t = 2 * L (f t) * L (deriv f t) := by
      simpa only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hd.pow 2).deriv
    rw [hdg]
    exact (enorm_sq_two_mul _ _).trans (add_le_add (hsq _) (hsq _))
  · have hcancel := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top
    rw [← one_mul ‖g y‖ₑ, ← hcancel, mul_assoc]
    apply mul_le_mul_right
    rw [mul_comm]
    refine le_trans ?_ (b := ∫⁻ _ in Icc a b, ‖g y‖ₑ) ?_
    · rw [setLIntegral_const, Real.volume_Icc]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hab) _
    · refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have h : ‖g y‖ₑ ≤ ‖g t‖ₑ := enorm_le_iff_norm_le.mpr (hmin ht)
      rw [show g t = (L (f t)) ^ 2 from rfl, enorm_pow] at h
      exact (h.trans (hsq _)).trans le_self_add

end

variable {n : ℕ} {a b x : V n} {f : V n → F} {j m : ℕ}
open Function

lemma step (hδ : 0 < δ) (hab : ∀ i, δ ≤ b i - a i)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ m f t) (hx : x ∈ Icc a b) (hj : j < m)
    (i : Fin n) {g : V n → ℝ≥0∞}
    (h0 : ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ j f t‖ₑ ^ 2 ≤ g t)
    (h1 : ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ (j + 1) f t‖ₑ ^ 2 ≤ g t) :
    ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2 ≤ 2 * (1 + (ENNReal.ofReal δ)⁻¹) *
      ∫⁻ z, g (update x i z) := by
  let I := Icc (a i) (b i)
  have hxi : x i ∈ I := ⟨hx.1 i, hx.2 i⟩
  have hu (z) (hz : z ∈ I) : update x i z ∈ Icc a b := by
    constructor
    · intro k
      by_cases h : k = i
      · rw [h, update_self]; exact hz.1
      · rw [update_of_ne h]; exact hx.1 k
    · intro k
      by_cases h : k = i
      · rw [h, update_self]; exact hz.2
      · rw [update_of_ne h]; exact hx.2 k
  have hj' : (1 : ℕ∞ω) + j ≤ m := by exact_mod_cast show 1 + j ≤ m by omega
  have hf' (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j f) t :=
    (hf t ht).iteratedFDeriv_right hj'
  have hl := line_bound hδ (hab i) (fun z hz =>
    (hf' _ (hu z hz)).comp z (contDiff_update 1 x i).contDiffAt) hxi
  rw [comp_apply, update_eq_self] at hl
  apply hl.trans
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' 2 _ (by norm_num)]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) (setLIntegral_le_lintegral _ _)
  intro z hz
  rw [two_mul]
  have ht := hu z hz
  refine add_le_add (h0 _ ht) (le_trans ?_ (h1 _ ht))
  have hd := (hf' _ ht).differentiableAt one_ne_zero
  rw [(hd.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_update x i z)).deriv]
  apply pow_le_pow_left'
  apply enorm_le_iff_norm_le.mpr
  refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
  rw [Pi.norm_single, norm_one, mul_one, norm_fderiv_iteratedFDeriv]

lemma bound_aux (hδ : 0 < δ) (hab : ∀ i, δ ≤ b i - a i)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ m f t)
    {g : V n → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ k ≤ m, ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ k f t‖ₑ ^ 2 ≤ g t)
    (s : Finset (Fin n)) (hx : x ∈ Icc a b) (hj : j + s.card ≤ m) :
    ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2 ≤
      (2 * (1 + (ENNReal.ofReal δ)⁻¹)) ^ s.card *
      lmarginal (fun _ => volume) s g x := by
  induction s using Finset.induction generalizing j x with
  | empty =>
    simpa using h j (by simpa using hj) x hx
  | @insert i s hi ih =>
    have hC : 2 * (1 + (ENNReal.ofReal δ)⁻¹) ≠ ⊤ := by
      have : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
      finiteness
    rw [Finset.card_insert_of_notMem hi] at hj ⊢
    rw [lmarginal_insert _ hg hi, pow_succ' _ s.card, mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)]
    exact step hδ hab hf hx (by omega) i
      (g := fun t => _ * lmarginal (fun _ => volume) s g t)
      (fun _ ht => ih ht (by omega)) (fun _ ht => ih ht (by omega))

public lemma continuousOn_energy {s : Set (V n)} (hf : ∀ t ∈ s, ContDiffAt ℝ m f t) :
    ContinuousOn (fun t => ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f t‖ₑ ^ 2) s := by
  refine continuousOn_finsetSum _ fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : ContinuousOn (iteratedFDeriv ℝ i f) s :=
    fun t ht => ((hf t ht).continuousAt_iteratedFDeriv (by exact_mod_cast hi')).continuousWithinAt
  exact (ENNReal.continuous_pow 2).comp_continuousOn hc.enorm

/-- Point evaluation of derivatives, bounded by classical Sobolev norms.
The constant depends only on dimension and a lower bound for side lengths. -/
public theorem bound (hδ : 0 < δ) (hab : ∀ i, δ ≤ b i - a i)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ m f t)
    (hx : x ∈ Icc a b) (hj : j + n ≤ m) :
    ‖iteratedFDeriv ℝ j f x‖ₑ ^ 2 ≤ (2 * (1 + (ENNReal.ofReal δ)⁻¹)) ^ n *
      ∫⁻ t in Icc a b, ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f t‖ₑ ^ 2 := by
  classical
  let g (t) := ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i f t‖ₑ ^ 2
  have hc : ContinuousOn g (Icc a b) := continuousOn_energy hf
  have hm : Measurable ((Icc a b).indicator g) := by
    rw [← piecewise_eq_indicator]
    exact hc.measurable_piecewise continuousOn_const measurableSet_Icc
  have h : ∀ k ≤ m, ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ k f t‖ₑ ^ 2 ≤ (Icc a b).indicator g t := by
    intro k hk t ht
    rw [indicator_of_mem ht]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f t‖ₑ ^ 2)
      (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))
  rw [← lintegral_indicator measurableSet_Icc]
  simpa only [Finset.card_univ, Fintype.card_fin, lmarginal_univ] using!
    bound_aux (j := j) hδ hab hf hm h Finset.univ hx (by simpa using hj)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box
