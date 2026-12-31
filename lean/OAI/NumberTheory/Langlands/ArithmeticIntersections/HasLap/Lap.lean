module

public import OAI.Analysis.Langlands.LaplaceConvolution
import OAI.Analysis.Langlands.InversionAE

/-!
# Laplace helpers for the theta smoothing argument

Real functions treated via complex Laplace. Includes a positivity criterion upgrading
Laplace convergence of one sign to both via a known convolution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Complex MeasureTheory Filter
open scoped ComplexConjugate

/-- Laplace integrability and value (positive sign). -/
structure HasLap (f : ℝ → ℝ) (z w : ℂ) : Prop where
  i : LaplaceIntegrable (fun x => (f x : ℂ)) z
  eq : laplace (fun x => (f x : ℂ)) z = w

variable {f g : ℝ → ℝ} {z v w : ℂ}

namespace HasLap

lemma unique (h : HasLap f z v) (h' : HasLap f z w) : v = w := h.eq.symm.trans h'.eq

lemma integrable (hf : HasLap f 0 w) : Integrable f :=
  (laplaceIntegrable_zero.mp hf.i).re

lemma add (hf : HasLap f z v) (hg : HasLap g z w) : HasLap (fun x => f x + g x) z (v+w) := by
  constructor
  · simp only [ofReal_add]
    exact hf.i.add hg.i
  · simp only [ofReal_add, laplace_add hf.i hg.i, hf.eq, hg.eq]

lemma sub (hf : HasLap f z v) (hg : HasLap g z w) : HasLap (fun x => f x - g x) z (v-w) := by
  constructor
  · simp only [ofReal_sub]
    exact hf.i.sub hg.i
  · simp only [ofReal_sub, laplace_sub hf.i hg.i, hf.eq, hg.eq]

lemma mul (hf : HasLap f z w) (c : ℝ) : HasLap (fun x => c * f x) z (c*w) := by
  constructor
  · simp only [ofReal_mul]
    exact hf.i.const_smul _
  · simp only [ofReal_mul, laplace_const_mul, hf.eq]

lemma reflect (hf : HasLap f (-z) w) : HasLap (fun x => f (-x)) z w :=
  ⟨laplaceIntegrable_comp_neg.mpr hf.i, (laplace_comp_neg _ _).trans hf.eq⟩

lemma conjugate (hf : HasLap f z w) : HasLap f (conj z) (conj w) := by
  refine ⟨hf.i.of_re_eq (conj_re z), ?_⟩
  simpa [hf.eq] using laplace_conj (fun x => (f x : ℂ)) (conj z)

lemma shift (hf : HasLap f z w) (y : ℝ) :
    HasLap (fun x => f (x-y)) z (exp (z*y)*w) :=
  ⟨hf.i.comp_sub_right y, (laplace_comp_sub_right _ _ _).trans (by rw [hf.eq])⟩

open scoped Convolution in
lemma conv (hf : HasLap f z v) (hg : HasLap g z w) :
    HasLap (fun y => ∫ x, g (y-x) * f x) z (v*w) := by
  have e : (fun y => ((∫ x, g (y-x) * f x : ℝ) : ℂ)) =
      (fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y => (g y : ℂ)) := by
    ext1 y
    simp [convolution_def, ← integral_complex_ofReal, mul_comm]
  constructor
  · rw [e]
    exact hf.i.convolution _ hg.i
  · rw [e, laplace_mul_convolution hf.i hg.i, hf.eq, hg.eq]

lemma integral {μ : Measure ℝ} [SFinite μ] {F : ℝ → ℝ → ℝ} {V : ℝ → ℂ}
    (h : ∀ y, HasLap (F y) z (V y))
    (hi : Integrable (fun p : ℝ × ℝ => exp (z*p.2)*(F p.1 p.2 : ℂ)) (μ.prod volume)) :
    HasLap (fun x => ∫ y, F y x ∂μ) z (∫ y, V y ∂μ) := by
  constructor
  · simpa only [LaplaceIntegrable, smul_eq_mul, integral_const_mul,
      integral_complex_ofReal] using hi.integral_prod_right
  · simp only [laplace, smul_eq_mul, ← integral_complex_ofReal, ← integral_const_mul]
    rw [← integral_integral_swap (f := fun y x : ℝ => exp (z*x)*F y x) hi]
    exact integral_congr_ae (Eventually.of_forall fun y => (h y).eq)

lemma measureConv (hf : HasLap f z w) (hc : Continuous f)
    {μ : Measure ℝ} [SFinite μ] (he : Integrable (fun y : ℝ => exp (z*y)) μ) :
    HasLap (fun x => ∫ y, f (x-y) ∂μ) z ((∫ y, exp (z*y) ∂μ)*w) := by
  rw [← integral_mul_const]
  apply integral hf.shift
  rw [integrable_prod_iff (by fun_prop)]
  refine ⟨Eventually.of_forall fun y => (hf.shift y).i, ?_⟩
  refine (he.norm.mul_const (∫ x : ℝ, ‖exp (z*x) * f x‖)).congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  nth_rw 2 [← integral_add_right_eq_self _ y]
  simp [mul_add, exp_add, mul_assoc, mul_left_comm]

lemma ext (hf : Continuous f) (hg : Continuous g) (a : ℝ)
    (h : ∀ z : ℂ, z.re = a → ∃ v, HasLap f z v ∧ HasLap g z v) : f = g := by
  obtain ⟨_, h1, h2⟩ := h a rfl
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hf hg
  refine (ae_eq_of_laplace_eq h1.i h2.i (fun t => ?_)).mono (fun x hx => ofReal_injective hx)
  obtain ⟨_, h3, h4⟩ := h (a+I*t) (by simp)
  exact h3.eq.trans h4.eq.symm

lemma weighted_iff :
    LaplaceIntegrable (fun x => (f x : ℂ)) z ↔ Integrable (fun x => Real.exp (z.re*x)*f x) := by
  let g x := Real.exp (z.re*x)*f x
  have e x : ‖g x‖ = Real.exp (z.re*x)*‖(f x : ℂ)‖ := by simp [g]
  rw [laplaceIntegrable_iff]
  change _ ↔ Integrable g
  simp_rw [← e]
  constructor
  · rintro ⟨hm, hi⟩
    have hm' : AEStronglyMeasurable f := continuous_re.comp_aestronglyMeasurable hm
    exact (integrable_norm_iff (by unfold g; fun_prop)).mp hi
  · intro hi
    refine ⟨?_, hi.norm⟩
    have e' : f = fun x => g x / Real.exp (z.re*x) := by
      ext x; simp [g, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
    rw [e']
    simp only [div_eq_mul_inv]
    have := hi.aestronglyMeasurable
    fun_prop

lemma weighted (h : HasLap f z v) : Integrable (fun x => Real.exp (z.re*x)*f x) :=
  weighted_iff.mp h.i

lemma aeStrong (hf : HasLap f z v) : AEStronglyMeasurable f :=
  continuous_re.comp_aestronglyMeasurable hf.i.aestronglyMeasurable

/-- Existence and continuity of a convolution. -/
lemma conv_good (hf : HasLap f z v) (hg : Continuous g)
    (hb : ∃ C, ∀ y, ‖Real.exp (z.re*y)*g y‖ ≤ C) :
    (∀ y, Integrable (fun x => g (y-x)*f x)) ∧ Continuous (fun y => ∫ x, g (y-x)*f x) := by
  let F x := Real.exp (z.re*x)*f x
  let G y := Real.exp (z.re*y)*g y
  have hF : Integrable F := hf.weighted
  have hG : Continuous G := by unfold G; fun_prop
  obtain ⟨C, hC⟩ := hb
  have hm (y : ℝ) : AEStronglyMeasurable (fun x => G (y-x)*F x) := by
    have := hF.aestronglyMeasurable
    fun_prop
  have hb (y : ℝ) : ∀ᵐ x, ‖G (y-x)*F x‖ ≤ C * ‖F x‖ :=
    Eventually.of_forall fun x => (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have e y x : g (y-x)*f x = Real.exp (-(z.re*y)) * (G (y-x)*F x) := by
    unfold F G
    rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  simp_rw [e, integral_const_mul]
  refine ⟨fun y => ?_, Continuous.mul (by fun_prop) ?_⟩
  · exact ((hF.norm.const_mul C).mono' (hm y) (hb y)).const_mul _
  · exact continuous_of_dominated hm hb (hF.norm.const_mul C)
      (Eventually.of_forall fun x => by fun_prop)

lemma of_weighted (h : Integrable (fun x => Real.exp (z.re*x)*f x)) : ∃ v, HasLap f z v :=
  ⟨_, weighted_iff.mpr h, rfl⟩

/-- Positivity criterion upgrading convergence of the Laplace integral of the negative part.
`r` is a lower bound. -/
lemma of_conv {r : ℝ → ℝ} {c : ℂ}
    (hg : HasLap g z w) (hgc : Continuous g) (hp : ∀ y, 0 < g y)
    (hb : ∃ C, ∀ y, ‖Real.exp (z.re*y)*g y‖ ≤ C)
    (hr : HasLap r z v) (hm : AEStronglyMeasurable f)
    (hl : ∀ x, r x ≤ f x)
    (hi : ∀ y, Integrable (fun x => g (y-x)*f x))
    (hc : HasLap (fun y => ∫ x, g (y-x)*f x) z c) :
    ∃ d, HasLap f z d := by
  let F x := f x - r x
  have hF : AEStronglyMeasurable F := hm.sub hr.aeStrong
  have hc' : HasLap (fun y => ∫ x, g (y-x)*F x) z (c-v*w) := by
    simp_rw [F, mul_sub, integral_sub (hi _) ((hr.conv_good hgc hb).1 _)]
    exact hc.sub (hr.conv hg)
  let H : ℝ × ℝ → ℝ := fun p => Real.exp (z.re*p.1) * (g (p.1-p.2)*F p.2)
  have hH : Integrable H (volume.prod volume) := by
    have hM : AEStronglyMeasurable H (volume.prod volume) :=
      AEStronglyMeasurable.mul (by fun_prop)
        (AEStronglyMeasurable.mul (by fun_prop) hF.comp_snd)
    rw [integrable_prod_iff hM]
    constructor
    · refine Eventually.of_forall fun y => ?_
      simp only [H, F, mul_sub (g _)]
      exact ((hi y).sub ((hr.conv_good hgc hb).1 y)).const_mul _
    · have e p : ‖H p‖ = H p := Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp _).le (sub_nonneg.mpr (hl _))))
      simp_rw [e]
      simpa only [H, integral_const_mul] using! hc'.weighted
  let A := ∫ y, Real.exp (z.re*y)*g y
  have hA : 0 < A := integral_pos_of_integrable_nonneg_nonzero
    (by fun_prop) hg.weighted (fun y => mul_nonneg (Real.exp_pos _).le (hp y).le)
    (x := 0) (mul_pos (Real.exp_pos _) (hp _)).ne'
  have hFe : Integrable (fun x => Real.exp (z.re*x)*F x) := by
    refine (hH.integral_prod_right.div_const A).congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [div_eq_iff hA.ne', ← integral_add_right_eq_self _ x]
    unfold A H
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [add_sub_cancel_right, mul_add, Real.exp_add]
    ring
  obtain ⟨_, h⟩ := of_weighted (z := z) hFe
  exact ⟨_, by simpa only [F, sub_add_cancel] using h.add hr⟩

end HasLap
end OAI.NumberTheory.Langlands.ArithmeticIntersections
