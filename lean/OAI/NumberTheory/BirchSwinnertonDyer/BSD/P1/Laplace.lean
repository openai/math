module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Decay
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Filter MeasureTheory
open scoped Topology ComplexConjugate

section

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A locally dominated integral depending holomorphically on a parameter. -/
def HolomorphicIntegralAt (μ : Measure X) (F : ℂ → X → E) (z : ℂ) : Prop :=
  ∃ s ∈ 𝓝 z, (∀ w ∈ s, AEStronglyMeasurable (F w) μ) ∧
  (∀ᵐ x ∂μ, ∀ w ∈ s, AnalyticAt ℂ (F · x) w) ∧
  ∃ g : X → ℝ, Integrable g μ ∧ (∀ᵐ x ∂μ, ∀ w ∈ s, ‖F w x‖ ≤ g x)

namespace HolomorphicIntegralAt

variable {μ : Measure X} {F : ℂ → X → E} {z : ℂ}

lemma eventually (h : HolomorphicIntegralAt μ F z) :
    ∀ᶠ w in 𝓝 z, HolomorphicIntegralAt μ F w := by
  obtain ⟨s, hs, H⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hs] with w hw using ⟨s, hw, H⟩

lemma integrable (h : HolomorphicIntegralAt μ F z) : Integrable (F z) μ := by
  obtain ⟨s, hs, hm, _, g, hg, hle⟩ := h
  have hz := mem_of_mem_nhds hs
  exact hg.mono' (hm z hz) (hle.mono fun _ hx => hx z hz)

private lemma measurable_deriv (h : HolomorphicIntegralAt μ F z) :
    AEStronglyMeasurable (fun x => deriv (F · x) z) μ := by
  classical
  obtain ⟨s, hs, hm, ha, _⟩ := h
  have hz := mem_of_mem_nhds hs
  let S (w : ℂ) : X → E := if w ∈ s then fun x => slope (F · x) z w else 0
  apply aestronglyMeasurable_of_tendsto_ae (f := S) (𝓝[≠] z)
  · intro w
    unfold S
    split
    · exact aestronglyMeasurable_const.smul ((hm _ ‹_›).sub (hm _ hz))
    · exact aestronglyMeasurable_const
  · filter_upwards [ha] with x hx
    refine (hx z hz).differentiableAt.hasDerivAt.tendsto_slope.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with w hw
    simp [S, hw]

variable [CompleteSpace E]

lemma derivAt (h : HolomorphicIntegralAt μ F z) :
    HolomorphicIntegralAt μ (fun w x => deriv (F · x) w) z := by
  obtain ⟨s, hs, hdata⟩ := h
  obtain ⟨r, hr, hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let t := Metric.ball z (r / 2)
  have hts : t ⊆ s := (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hs'
  refine ⟨t, Metric.ball_mem_nhds _ (half_pos hr), ?_, ?_⟩
  · intro w hw
    apply measurable_deriv
    exact ⟨s, mem_of_superset (Metric.isOpen_ball.mem_nhds hw) hts, hdata⟩
  obtain ⟨_, ha, g, hg, hle⟩ := hdata
  refine ⟨ha.mono fun x hx w hw => (hx w (hts hw)).deriv, _, hg.div_const (r / 2), ?_⟩
  filter_upwards [ha, hle] with x hx hx'
  intro w hw
  have hd : DifferentiableOn ℂ (F · x) s :=
    fun y hy => (hx y hy).differentiableAt.differentiableWithinAt
  have hwr := Metric.mem_ball.mp hw
  have hsub : Metric.closedBall w (r / 2) ⊆ s :=
    (Metric.closedBall_subset_closedBall' (by linarith)).trans hs'
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hd.diffContOnCl_ball hsub) (fun y hy => hx' _ (hsub (Metric.sphere_subset_closedBall hy)))

lemma iterated (h : HolomorphicIntegralAt μ F z) (n : ℕ) :
    HolomorphicIntegralAt μ (fun w x => iteratedDeriv n (F · x) w) z := by
  induction n with
  | zero => simpa
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.derivAt

variable [NormedSpace ℝ E]

lemma hasDerivAt (h : HolomorphicIntegralAt μ F z) :
    HasDerivAt (fun w => ∫ x, F w x ∂μ) (∫ x, deriv (F · x) z ∂μ) z := by
  obtain ⟨t, ht, hm', _, g, hg, hle⟩ := h.derivAt
  have hi := h.integrable
  obtain ⟨s, hs, hm, ha, _⟩ := h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun w x => deriv (F · x) w) (inter_mem hs ht) (eventually_of_mem hs hm) hi
    (hm' z (mem_of_mem_nhds ht))
    (hle.mono fun _ hx w hw => hx w hw.2) hg
    (ha.mono fun _ hx w hw => (hx w hw.1).differentiableAt.hasDerivAt)).2

lemma analyticAt (h : HolomorphicIntegralAt μ F z) :
    AnalyticAt ℂ (fun w => ∫ x, F w x ∂μ) z := by
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h.eventually
  refine DifferentiableOn.analyticAt (s := s) ?_ hs
  exact fun w hw => (hs' w hw).hasDerivAt.differentiableAt.differentiableWithinAt

lemma iteratedDeriv_integral (h : HolomorphicIntegralAt μ F z) (n : ℕ) :
    iteratedDeriv n (fun w => ∫ x, F w x ∂μ) z =
      ∫ x, iteratedDeriv n (F · x) z ∂μ := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    refine Eq.trans ?_ (h.iterated n).hasDerivAt.deriv
    apply EventuallyEq.deriv_eq
    exact h.eventually.mono fun w hw => ih hw

end HolomorphicIntegralAt
end

/-! ### Laplace transform -/

variable {f g : ℝ → ℂ} {z : ℂ}

/-- Absolute convergence in a neighborhood. -/
def LaplaceAt (f : ℝ → ℂ) (z : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, Integrable (fun x : ℝ => Complex.exp (w * x) * f x)

lemma LaplaceAt.integrable (h : LaplaceAt f z) :
    Integrable (fun x : ℝ => Complex.exp (z * x) * f x) :=
  by have := Eventually.self_of_nhds h; exact this

lemma laplace_kernel_norm (c : ℂ) (z : ℂ) (x : ℝ) :
    ‖Complex.exp (z * x) * c‖ = Real.exp (z.re * x) * ‖c‖ := by
  simp [Complex.norm_exp, Complex.mul_re]

lemma LaplaceAt.holomorphic (h : LaplaceAt f z) :
    HolomorphicIntegralAt volume (fun w x => Complex.exp (w * (x : ℝ)) * f x) z := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have hi : ∀ w ∈ Metric.closedBall z r,
      Integrable (fun x : ℝ => Complex.exp (w * x) * f x) := fun _ hw => h hw
  have h₁ := hi (z - r) (by simp [Metric.mem_closedBall, abs_of_pos hr])
  have h₂ := hi (z + r) (by simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr])
  refine ⟨_, Metric.closedBall_mem_nhds z hr, fun w hw => (hi w hw).1,
    .of_forall (fun x w _ => ?_), _, h₁.norm.add h₂.norm, .of_forall (fun x w hw => ?_)⟩
  · exact ((analyticAt_id.mul analyticAt_const).cexp).mul analyticAt_const
  · simp only [Pi.add_apply, laplace_kernel_norm]
    rcases le_total 0 x with hx | hx
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr 3
      rw [Complex.add_re, Complex.ofReal_re, ← sub_le_iff_le_add', ← Complex.sub_re]
      exact (Complex.re_le_norm _).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonpos_right ?_ hx
      rw [Complex.sub_re, Complex.ofReal_re, sub_le_comm, ← Complex.sub_re]
      refine (Complex.re_le_norm _).trans ?_
      rwa [← dist_eq_norm, dist_comm]

lemma LaplaceAt.analyticAt (h : LaplaceAt f z) : AnalyticAt ℂ (laplace f) z :=
  h.holomorphic.analyticAt

lemma analyticAt_laplace
    (h : ∀ᶠ w in 𝓝 z, Integrable (fun x : ℝ => Complex.exp (w * x) * f x)) :
    AnalyticAt ℂ (laplace f) z :=
  LaplaceAt.analyticAt h

lemma iteratedDeriv_laplace_kernel (c : ℂ) (x : ℝ) (z : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w => Complex.exp (w * x) * c) z =
      (x : ℂ) ^ n * Complex.exp (z * x) * c := by
  simp_rw [mul_comm _ (x : ℂ)]
  rw [iteratedDeriv_mul_const_field, iteratedDeriv_cexp_const_mul]

lemma LaplaceAt.integrable_moment (h : LaplaceAt f z) (n : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (z * x) * f x) := by
  simpa only [iteratedDeriv_laplace_kernel] using (h.holomorphic.iterated n).integrable

lemma LaplaceAt.iterated_eq (h : LaplaceAt f z) (n : ℕ) :
    iteratedDeriv n (laplace f) z =
      ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (z * x) * f x := by
  unfold laplace
  rw [h.holomorphic.iteratedDeriv_integral]
  simp only [iteratedDeriv_laplace_kernel]

lemma laplace_shift (f : ℝ → ℂ) (c : ℝ) (z : ℂ) :
    laplace (fun x => f (x - c)) z = Complex.exp (z * c) * laplace f z := by
  unfold laplace
  rw [← integral_add_right_eq_self _ c, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

lemma laplace_reflect (f : ℝ → ℂ) (z : ℂ) :
    laplace (fun x => f (-x)) z = laplace f (-z) := by
  unfold laplace
  rw [← integral_neg_eq_self]
  simp

lemma laplace_conj (f : ℝ → ℂ) (z : ℂ) :
    laplace (fun x => conj (f x)) z = conj (laplace f (conj z)) := by
  unfold laplace
  rw [← integral_conj]
  simp [← Complex.exp_conj]

lemma laplace_mul_exp (f : ℝ → ℂ) (c z : ℂ) :
    laplace (fun x => Complex.exp (c * x) * f x) z = laplace f (z + c) := by
  simp [laplace, add_mul, Complex.exp_add, mul_assoc]

@[simp] lemma laplace_zero : laplace 0 = 0 := by ext z; simp [laplace]

lemma laplace_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) :
    laplace (fun x => c * f x) z = c * laplace f z := by
  unfold laplace
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm ..)

lemma laplace_neg (f : ℝ → ℂ) (z : ℂ) : laplace (-f) z = -laplace f z := by
  simp [laplace, integral_neg]

lemma laplace_add
    (hf : Integrable (fun x : ℝ => Complex.exp (z * x) * f x))
    (hg : Integrable (fun x : ℝ => Complex.exp (z * x) * g x)) :
    laplace (f + g) z = laplace f z + laplace g z := by
  simp only [laplace, Pi.add_apply, mul_add]
  exact integral_add hf hg

lemma LaplaceAt.add (hf : LaplaceAt f z) (hg : LaplaceAt g z) : LaplaceAt (f + g) z := by
  filter_upwards [hf, hg] with w hw hw'
  simp only [Pi.add_apply, mul_add]
  exact hw.add hw'

lemma LaplaceAt.laplace_add_eventually (hf : LaplaceAt f z) (hg : LaplaceAt g z) :
    laplace (f + g) =ᶠ[𝓝 z] laplace f + laplace g :=
  (Eventually.and hf hg).mono fun _ hw => laplace_add hw.1 hw.2

lemma LaplaceAt.iterated_add (hf : LaplaceAt f z) (hg : LaplaceAt g z) (n : ℕ) :
    iteratedDeriv n (laplace (f + g)) z =
      iteratedDeriv n (laplace f) z + iteratedDeriv n (laplace g) z := by
  rw [(hf.laplace_add_eventually hg).iteratedDeriv_eq n,
    iteratedDeriv_add hf.analyticAt.contDiffAt hg.analyticAt.contDiffAt]

lemma iteratedDeriv_laplace_const_mul (c : ℂ) (f : ℝ → ℂ) (z : ℂ) (n : ℕ) :
    iteratedDeriv n (laplace (fun x => c * f x)) z = c * iteratedDeriv n (laplace f) z := by
  rw [funext (laplace_const_mul c f), iteratedDeriv_const_mul_field]

lemma LaplaceAt.iterated_shift (hf : LaplaceAt f z) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (laplace (fun x => f (x - c))) z =
      ∑ k ∈ Finset.range (n + 1),
        ↑(n.choose k) * iteratedDeriv k (laplace f) z *
          ((c : ℂ) ^ (n - k) * Complex.exp (c * z)) := by
  have : laplace (fun x => f (x - c)) = fun w => laplace f w * Complex.exp (c * w) := by
    ext w
    rw [laplace_shift, mul_comm w, mul_comm _ (laplace f w)]
  rw [this, iteratedDeriv_fun_mul hf.analyticAt.contDiffAt (g := fun w => Complex.exp (c * w))
    ((analyticAt_const.mul analyticAt_id).cexp.contDiffAt)]
  simp only [iteratedDeriv_cexp_const_mul]

lemma LaplaceAt.conjugate (hf : LaplaceAt f (conj z)) :
    LaplaceAt (fun x => conj (f x)) z := by
  filter_upwards [Complex.continuous_conj.continuousAt.eventually hf] with w hw
  simpa [← Complex.exp_conj] using
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hw

lemma LaplaceAt.iterated_conj (hf : LaplaceAt f (conj z)) (n : ℕ) :
    iteratedDeriv n (laplace (fun x => conj (f x))) z =
      conj (iteratedDeriv n (laplace f) (conj z)) := by
  rw [hf.conjugate.iterated_eq, hf.iterated_eq, ← integral_conj]
  simp [← Complex.exp_conj]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
