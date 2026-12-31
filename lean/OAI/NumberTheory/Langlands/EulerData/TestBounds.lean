module

public import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.NumberTheory.Langlands.EulerData.LFuncEuler
public import OAI.NumberTheory.Langlands.ArchBasic
public import OAI.Analysis.Langlands.FourierBasic

/-!
# Dominated convergence for the local trace and Laplace transform

We use tests satisfying an exponential bound and a Lipschitz estimate on
an interval around zero, with explicit constants. Both the trace and the
Laplace transform satisfy dominated convergence under these uniform bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate

structure TestBounds (a C L r : ℝ) (h : ℝ → ℂ) : Prop where
  half_lt : 1/2 < a
  measurable : Measurable h
  decay (x : ℝ) : ‖h x‖ ≤ C * Real.exp (-a * |x|)
  lip {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) : ‖h x - h y‖ ≤ L * |x-y|

namespace TestBounds

open Analysis.Langlands

variable {a C L r : ℝ} {h : ℝ → ℂ}

lemma bound_zero (hh : TestBounds a C L r h) : ‖h 0‖ ≤ C := by
  simpa using hh.decay 0

lemma nonneg (hh : TestBounds a C L r h) : 0 ≤ C :=
  (norm_nonneg _).trans hh.bound_zero

lemma pos (hh : TestBounds a C L r h) : 0 < a :=
  lt_trans (by norm_num) hh.half_lt

lemma bound (hh : TestBounds a C L r h) (x : ℝ) : ‖h x‖ ≤ C := by
  refine (hh.decay x).trans (mul_le_of_le_one_right hh.nonneg ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hh.pos.le) (abs_nonneg _))

private abbrev lip' (C L : ℝ) := max L (C+C)

private lemma lip_zero (hh : TestBounds a C L r h) (hr : 1 ≤ r) {x : ℝ} (hx : 0 < x) :
    ‖h x - h 0‖ ≤ lip' C L * x := by
  rcases le_total x r with hxr|hxr
  · have hc := hh.lip (x := x) (y := 0) (by rwa [abs_of_pos hx]) (by rw [abs_zero]; linarith)
    rw [sub_zero, abs_of_pos hx] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hx.le)
  · calc
      _ ≤ C + C := (norm_sub_le ..).trans (add_le_add (hh.bound x) hh.bound_zero)
      _ ≤ (C + C) * x := le_mul_of_one_le_right (add_nonneg hh.nonneg hh.nonneg) (hr.trans hxr)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hx.le

lemma adjoint (hh : TestBounds a C L r h) :
    TestBounds a C L r (fun x ↦ conj (h (-x))) where
  half_lt := hh.half_lt
  measurable := by have := hh.measurable; fun_prop
  decay x := by simpa using hh.decay (-x)
  lip {x y} hx hy := by
    rw [← map_sub, RCLike.norm_conj]
    simpa only [neg_sub_neg, abs_sub_comm y x] using
      hh.lip (x := -x) (y := -y) (by simpa using hx) (by simpa using hy)

variable {g : ℕ → ℝ → ℂ}

private lemma arch_dom (hg : ∀ n, TestBounds a C L r (g n)) (hr : 1 ≤ r)
    {μ : ℂ} (hμ : 0 ≤ μ.re) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧
      ∀ n, ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖archIntegrand μ (g n) x‖ ≤ f x := by
  let t := 1/2 + μ
  have ht' : 0 < t.re := by simp [t]; linarith
  have h1 := (integrable_archDensity_mul ht').integrable.mul_const (lip' C L)
  have h2 := (integrable_archKernel_sub ht' (by simp : 0 < (1 : ℂ).re)).integrable.norm.mul_const C
  refine ⟨_, h1.add h2, ?_⟩
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Pi.add_apply, archIntegrand_eq]
  change ‖archKernel t x * _ - _‖ ≤ _
  rw [show archKernel t x * g n x - archKernel 1 x * g n 0 =
    archKernel t x * (g n x - g n 0) + (archKernel t x - archKernel 1 x) * g n 0 by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, ← norm_archKernel _ hx, mul_assoc, mul_comm x]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((hg n).lip_zero hr hx) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hg n).bound_zero (norm_nonneg _))

lemma archIntegrable (hh : TestBounds a C L r h) (hr : 1 ≤ r)
    {μ : ℂ} (hμ : 0 ≤ μ.re) : ArchIntegrable μ h := by
  obtain ⟨f, hf, he⟩ := arch_dom (fun _ ↦ hh) hr hμ
  exact hf.integrable.mono' (measurable_archIntegrand _ hh.measurable).aestronglyMeasurable (he 0)

private lemma tendsto_archDist (hg : ∀ n, TestBounds a C L r (g n)) (hr : 1 ≤ r)
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)))
    {μ : ℂ} (hμ : 0 ≤ μ.re) :
    Tendsto (fun n ↦ archDist μ (g n)) atTop (𝓝 (archDist μ h)) := by
  unfold archDist
  refine Tendsto.add (tendsto_const_nhds.mul (ht 0)) ?_
  obtain ⟨f, hf, he⟩ := arch_dom hg hr hμ
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (measurable_archIntegrand _ (hg n).measurable).aestronglyMeasurable)
    hf.integrable he (ae_of_all _ (fun x ↦ ?_))
  simp only [archIntegrand_eq]
  exact (tendsto_const_nhds.mul (ht x)).sub (tendsto_const_nhds.mul (ht 0))

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}

private lemma prime_dom (hD : D.Tempered) (hg : ∀ n, TestBounds a C L r (g n)) :
    ∃ f : FinPlace K × ℕ+ → ℝ, Summable f ∧ ∀ n p, ‖D.primeTerm (g n) p‖ ≤ f p := by
  let s : ℂ := 1/2 + a
  have hs : 0 + 1 < s.re := by simp [s]; linarith [(hg 0).half_lt]
  refine ⟨_, (hD.growth.summable_vonMangoldtTerm hs).norm.mul_left C, fun n p ↦ ?_⟩
  rw [primeTerm, norm_mul]
  apply (mul_le_mul_of_nonneg_left ((hg n).decay _) (norm_nonneg _)).trans
  rw [abs_of_pos (primeTimeK_pos _), primeWeightK, ofReal_mul, norm_mul, norm_mul,
    norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, vonMangoldtTerm,
    norm_mul, norm_mul, norm_real, norm_exp_neg_mul,
    show -s.re * primeTimeK p = -primeTimeK p / 2 + -a * primeTimeK p by
      simp [s]; ring, Real.exp_add]
  exact le_of_eq (by ring)

lemma summable_primeTerm (hh : TestBounds a C L r h) (hD : D.Tempered) :
    Summable (D.primeTerm h) := by
  obtain ⟨f, hf, he⟩ := prime_dom hD (fun _ ↦ hh)
  exact hf.of_norm_bounded (he 0)

private lemma tendsto_half (hD : D.Tempered)
    (hg : ∀ n, TestBounds a C L r (g n)) (hr : 1 ≤ r)
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x))) :
    Tendsto (fun n ↦ D.half (g n)) atTop (𝓝 (D.half h)) := by
  unfold half
  refine Tendsto.add (Tendsto.sub ?_ (tendsto_const_nhds.mul (ht 0))) ?_
  · obtain ⟨f, hf, he⟩ := prime_dom hD hg
    exact tendsto_tsum_of_dominated_convergence hf
      (fun p ↦ tendsto_const_nhds.mul (ht _)) (Eventually.of_forall he)
  · exact tendsto_multiset_sum (f := fun μ n ↦ archDist μ (g n)) _
      (fun μ hμ ↦ tendsto_archDist hg hr ht (hD.shifts_nonneg μ hμ))

lemma tendsto_trace (hD : D.Tempered)
    (hg : ∀ n, TestBounds a C L r (g n)) (hr : 1 ≤ r)
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x))) :
    Tendsto (fun n ↦ D.trace (g n)) atTop (𝓝 (D.trace h)) :=
  (tendsto_half hD hg hr ht).add
    (tendsto_half hD (fun n ↦ (hg n).adjoint) hr (fun x ↦ (ht (-x)).star)).star

private lemma integrable_dom (ha : 1/2 < a) (C : ℝ) :
    Integrable (fun x ↦ C * Real.exp ((1/2 - a) * |x|)) := by
  refine Integrable.const_mul ?_ _
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic (show 0 < -(1/2-a) by linarith) 0).congr_fun
      (fun x hx ↦ ?_) measurableSet_Iic
    simp only [abs_of_nonpos (show x ≤ 0 from hx), neg_mul, mul_neg]
  · refine (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    simp only [abs_of_pos (show 0 < x from hx)]

variable {z : ℂ}

private lemma laplace_dom (hh : TestBounds a C L r h) (hz : |z.re| ≤ 1/2) (x : ℝ) :
    ‖exp (z*x) • h x‖ ≤ C * Real.exp ((1/2 - a)*|x|) := by
  rw [norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    sub_mul, sub_eq_add_neg, ← neg_mul, Real.exp_add, mul_left_comm]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hh.decay x) (norm_nonneg _) (Real.exp_pos _).le
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg x)

lemma laplaceIntegrable (hh : TestBounds a C L r h) (hz : |z.re| ≤ 1/2) :
    LaplaceIntegrable h z :=
  (integrable_dom hh.half_lt C).mono' (by have := hh.measurable; fun_prop)
    (ae_of_all _ (hh.laplace_dom hz))

lemma integrable (hh : TestBounds a C L r h) : Integrable h :=
  laplaceIntegrable_zero.mp (hh.laplaceIntegrable (by norm_num))

def laplaceBound (a C : ℝ) : ℝ :=
  ∫ x, C * Real.exp ((1/2 - a) * |x|)

lemma norm_laplace_le (hh : TestBounds a C L r h) (hz : |z.re| ≤ 1/2) :
    ‖laplace h z‖ ≤ laplaceBound a C :=
  norm_integral_le_of_norm_le (integrable_dom hh.half_lt C)
    (ae_of_all _ (hh.laplace_dom hz))

lemma tendsto_laplace (hg : ∀ n, TestBounds a C L r (g n))
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x))) (hz : |z.re| ≤ 1/2) :
    Tendsto (fun n ↦ laplace (g n) z) atTop (𝓝 (laplace h z)) :=
  tendsto_integral_of_dominated_convergence _
    (fun n ↦ by have := (hg n).measurable; fun_prop) (integrable_dom (hg 0).half_lt C)
    (fun n ↦ ae_of_all _ ((hg n).laplace_dom hz))
    (ae_of_all _ fun x ↦ tendsto_const_nhds.smul (ht x))

lemma cut (hh : TestBounds a C L r h) {R : ℝ} (hR : r ≤ R) :
    TestBounds a C L r ((Icc (-R) R).indicator h) where
  half_lt := hh.half_lt
  measurable := hh.measurable.indicator measurableSet_Icc
  decay x := (norm_indicator_le_norm_self _ _).trans (hh.decay x)
  lip {x y} hx hy := by
    rw [indicator_of_mem (show x ∈ Icc (-R) R from abs_le.mp (hx.trans hR)),
        indicator_of_mem (show y ∈ Icc (-R) R from abs_le.mp (hy.trans hR))]
    exact hh.lip hx hy

end TestBounds
end OAI.NumberTheory.Langlands.EulerData
