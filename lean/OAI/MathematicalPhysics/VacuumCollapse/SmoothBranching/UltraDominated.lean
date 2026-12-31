module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Jets and dominated integrals

`JetDominated μ k f x` packages hypotheses for differentiating under the
integral through order k. The integrand depends on a finite-dimensional
parameter, with a local integrable bound for its jet. We give the iterated
derivative formula and jet norm estimate.

Also versions using `JetAt`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed
open Filter Topology MeasureTheory

universe u

variable {E F : Type u} {α : Type*} [MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def JetDominated (μ : Measure α) (k : ℕ) (f : α → E → F) (x : E) : Prop :=
  (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun a => f a y) μ) ∧
  ∃ s ∈ 𝓝 x, ∃ g : α → ℝ, Integrable g μ ∧ ∀ᵐ a ∂μ, ∀ y ∈ s,
    ContDiffAt ℝ k (f a) y ∧ jnorm k (f a) y ≤ g a

variable {μ : Measure α} {k : ℕ} {f : α → E → F} {x : E}

namespace JetDominated

theorem deriv_meas [FiniteDimensional ℝ E]
    (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun a => f a y) μ)
    (hd : ∀ᵐ a ∂μ, DifferentiableAt ℝ (f a) x) :
    AEStronglyMeasurable (fun a => fderiv ℝ (f a) x) μ := by
  have step (v : E) : AEStronglyMeasurable (fun a => fderiv ℝ (f a) x v) μ := by
    have ht : Tendsto (fun t : ℝ => x + t⁻¹ • v) atTop (𝓝 x) := by
      have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa only [zero_smul, add_zero] using (hi.smul_const v).const_add x
    obtain ⟨t, ht, hm'⟩ := exists_seq_forall_of_frequently (ht.eventually hm).frequently
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => ((hm' i).sub hm.self_of_nhds).const_smul (t i))
      (hd.mono fun _ h => h.hasFDerivAt.lim v (tendsto_norm_atTop_atTop.comp ht))
  let b := Module.finBasis ℝ E
  let L i := ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap
  have e (T : E →L[ℝ] F) : T = ∑ i, L i (T (b i)) := by
    ext v
    rw [sum_apply]
    simpa only [map_sum, map_smul] using! congrArg T (b.sum_repr v).symm
  rw [funext (fun a => e (fderiv ℝ (f a) x))]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (L i).continuous.comp_aestronglyMeasurable (step (b i))

theorem of_le (h : JetDominated μ k f x) {j} (hj : j ≤ k) : JetDominated μ j f x := by
  obtain ⟨hm, s, hs, g, hg, h⟩ := h
  exact ⟨hm, s, hs, g, hg, h.mono fun _ H y hy =>
    ⟨(H y hy).1.of_le (by exact_mod_cast hj), (jnorm_mono hj).trans (H y hy).2⟩⟩

theorem eventually (h : JetDominated μ k f x) :
    ∀ᶠ y in 𝓝 x, JetDominated μ k f y := by
  obtain ⟨hm, s, hs, g, hg, h⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr hm, eventually_mem_nhds_iff.mpr hs]
    with y hm hs using ⟨hm, s, hs, g, hg, h⟩

theorem mono_measure (h : JetDominated μ k f x) {ν : Measure α} (hle : ν ≤ μ) :
    JetDominated ν k f x := by
  obtain ⟨hm, s, hs, g, hg, h⟩ := h
  exact ⟨hm.mono fun _ h => h.mono_measure hle, s, hs, g, hg.mono_measure hle,
    h.filter_mono (ae_mono hle)⟩

theorem ae_cd (h : JetDominated μ k f x) : ∀ᵐ a ∂μ, ContDiffAt ℝ k (f a) x := by
  obtain ⟨-, s, hs, g, -, h⟩ := h
  exact h.mono fun _ h => (h _ (mem_of_mem_nhds hs)).1

theorem integrable (h : JetDominated μ k f x) : Integrable (fun a => f a x) μ := by
  obtain ⟨hm, s, hs, g, hg, h⟩ := h
  exact hg.mono' hm.self_of_nhds (h.mono fun _ h =>
    (norm_le_jnorm ..).trans (h _ (mem_of_mem_nhds hs)).2)

theorem continuousAt (h : JetDominated μ k f x) :
    ContinuousAt (fun y => ∫ a, f a y ∂μ) x := by
  obtain ⟨s, hs, g, hg, h'⟩ := h.2
  refine continuousAt_of_dominated h.1 ?_ hg (h.ae_cd.mono fun _ h => h.continuousAt)
  filter_upwards [hs] with y hy
  exact h'.mono fun _ h => (norm_le_jnorm ..).trans (h y hy).2

variable [FiniteDimensional ℝ E]

protected theorem fderiv (h : JetDominated μ (k+1) f x) :
    JetDominated μ k (fun a => fderiv ℝ (f a)) x := by
  obtain ⟨s, hs, g, hg, h'⟩ := h.2
  refine ⟨h.eventually.mono fun _ h => deriv_meas h.1
    (h.ae_cd.mono fun _ h => h.differentiableAt (by simp)), s, hs, g, hg, ?_⟩
  exact h'.mono fun _ h y hy =>
    ⟨(h y hy).1.fderiv_right (by simp), jnorm_fderiv_le.trans (h y hy).2⟩

theorem hasFDerivAt (h : JetDominated μ (k+1) f x) :
    HasFDerivAt (fun y => ∫ a, f a y ∂μ) (∫ a, fderiv ℝ (f a) x ∂μ) x := by
  obtain ⟨s, hs, g, hg, h'⟩ := h.2
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y a => fderiv ℝ (f a) y)
    hs h.1 h.integrable h.fderiv.1.self_of_nhds ?_ hg ?_
  · exact h'.mono fun _ h _ hy => (norm_le_jnorm k ..).trans (jnorm_fderiv_le.trans (h _ hy).2)
  · exact h'.mono fun _ h _ hy => ((h _ hy).1.differentiableAt (by simp)).hasFDerivAt

theorem contDiffAt (h : JetDominated μ k f x) :
    ContDiffAt ℝ k (fun y => ∫ a, f a y ∂μ) x := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨_, h.eventually, fun _ h =>
      (continuousAt h).continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, h.eventually, fun _ h =>
      hasFDerivAt h⟩, ih h.fderiv⟩

/- The induction below follows that for compact joint families (changing codomain). -/

omit [FiniteDimensional ℝ E] in
private theorem int_map (L : E ≃ₗᵢ[ℝ] F) {g : α → E}
    (h : Integrable g μ) : Integrable (fun a => L (g a)) μ :=
  L.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp h

omit [FiniteDimensional ℝ E] in
private theorem map_integral (L : E ≃ₗᵢ[ℝ] F) (g : α → E) :
    L (∫ a, g a ∂μ) = ∫ a, L (g a) ∂μ :=
  (L.toContinuousLinearEquiv.integral_comp_comm _).symm

theorem integrable_iter (h : JetDominated μ k f x) :
    Integrable (fun a => iteratedFDeriv ℝ k (f a) x) μ := by
  induction k generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    exact int_map L h.integrable
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    have z := int_map (E := E [×k]→L[ℝ] E →L[ℝ] F) (F := E [×k.succ]→L[ℝ] F)
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
      (μ := μ) (g := fun a => iteratedFDeriv ℝ k (fderiv ℝ (f a)) x)
      (ih h.fderiv)
    exact z

theorem iter_eq (h : JetDominated μ k f x) :
    iteratedFDeriv ℝ k (fun y => ∫ a, f a y ∂μ) x =
      ∫ a, iteratedFDeriv ℝ k (f a) x ∂μ := by
  induction k generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    exact map_integral L _
  | succ k ih =>
    have he : fderiv ℝ (fun y => ∫ a, f a y ∂μ) =ᶠ[𝓝 x]
        fun y => ∫ a, fderiv ℝ (f a) y ∂μ :=
      h.eventually.mono fun _ h => h.hasFDerivAt.fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    rw [(he.iteratedFDeriv ℝ k).self_of_nhds.trans (ih h.fderiv)]
    let L := (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
    exact map_integral (E := E [×k]→L[ℝ] E →L[ℝ] F) (F := E [×k.succ]→L[ℝ] F) L
      (μ := μ) (fun a => iteratedFDeriv ℝ k (fderiv ℝ (f a)) x)

theorem integrable_jnorm (h : JetDominated μ k f x) :
    Integrable (fun a => jnorm k (f a) x) μ := by
  induction k with
  | zero =>
    simp only [jnorm_zero]
    exact h.integrable.norm
  | succ k ih =>
    simp only [jnorm_succ]
    exact (ih (h.of_le (Nat.le_succ _))).sup h.integrable_iter.norm

theorem jnorm_le (h : JetDominated μ k f x) :
    jnorm k (fun y => ∫ a, f a y ∂μ) x ≤ ∫ a, jnorm k (f a) x ∂μ := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [(h.of_le hj).iter_eq]
  exact norm_integral_le_of_norm_le h.integrable_jnorm
    (.of_forall fun _ => iteratedFDeriv_le_jnorm hj)

/-! ## Interval integrals -/

section
variable {p q : ℝ} {ν : Measure ℝ} {g : ℝ → E → F}
variable (h : JetDominated (ν.restrict (Set.uIoc p q)) k g x)
include h

theorem interval_cd : ContDiffAt ℝ k (fun y => ∫ a in p..q, g a y ∂ν) x := by
  rcases le_total p q with e|e
  · rw [Set.uIoc_of_le e] at h
    simp only [intervalIntegral.integral_of_le e]
    exact h.contDiffAt
  · rw [Set.uIoc_of_ge e] at h
    simp only [intervalIntegral.integral_of_ge e]
    exact h.contDiffAt.neg

theorem interval_iter :
    iteratedFDeriv ℝ k (fun y => ∫ a in p..q, g a y ∂ν) x =
      ∫ a in p..q, iteratedFDeriv ℝ k (g a) x ∂ν := by
  rcases le_total p q with e|e
  · rw [Set.uIoc_of_le e] at h
    simp only [intervalIntegral.integral_of_le e]
    exact h.iter_eq
  · rw [Set.uIoc_of_ge e] at h
    simp only [intervalIntegral.integral_of_ge e]
    change iteratedFDeriv ℝ k (-(fun y => _)) x = _
    rw [iteratedFDeriv_neg, Pi.neg_apply, h.iter_eq]

theorem interval_jnorm :
    jnorm k (fun y => ∫ a in p..q, g a y ∂ν) x ≤
      ∫ a in Set.uIoc p q, jnorm k (g a) x ∂ν := by
  rcases le_total p q with e|e
  · simp only [intervalIntegral.integral_of_le e, ← Set.uIoc_of_le e]
    exact h.jnorm_le
  · simp only [intervalIntegral.integral_of_ge e, ← Set.uIoc_of_ge e]
    exact jnorm_neg.trans_le h.jnorm_le

end

end JetDominated

/-! ## Total jet bound -/

namespace Ultra

variable [FiniteDimensional ℝ E]

/-- Packages differentiation under the integral and a bound for
the total jet norm. -/
structure JetLoad (b : Budget) (k : Hy ℕ) (A : Hy ℝ) (μ : Hy (Measure α))
    (f : Hy (α → E → F)) (x : Hy E) : Prop where
  dom : Ev (JetDominated μ k f x)
  total : (∫ a, jnorm k (f a) x ∂μ) ≲[b] A

namespace JetLoad

variable {b : Budget} {μ : Hy (Measure α)} {k : Hy ℕ} {A B : Hy ℝ}
variable {f : Hy (α → E → F)} {x : Hy E}

theorem integral (h : JetLoad b k A μ f x) :
    JetAt b k A (fun y => ∫ a, f a y ∂μ) x :=
  .of_bound h.total (h.dom.mono fun h => ⟨h.contDiffAt, h.jnorm_le⟩)

theorem interval {ν : Hy (Measure ℝ)} {p q : Hy ℝ} {f : Hy (ℝ → E → F)}
    (h : JetLoad b k A (ν.restrict (Set.uIoc p q)) f x) :
    JetAt b k A (fun y => ∫ a in p..q, f a y ∂ν) x :=
  .of_bound h.total (h.dom.mono fun h => ⟨h.interval_cd, h.interval_jnorm⟩)

omit [FiniteDimensional ℝ E] in
theorem mono (h : JetLoad b k A μ f x) (hle : A ≲[b] B) : JetLoad b k B μ f x :=
  ⟨h.dom, h.total.trans hle⟩

variable [Nonempty α] {g : Hy (α → ℝ)} {s : Hy (Set E)} {t : Hy (Set α)}

theorem of_center
    (hd : Ev (JetDominated μ k f x))
    (ht : Ev (∀ᵐ a ∂μ, a ∈ t))
    (hg : Ev (Integrable g μ))
    (h : ∀ a : Hy α, Ev (a ∈ t) → JetAt b k (g a) (f a) x) :
    JetLoad b k (∫ a, |g a| ∂μ) μ f x := by
  obtain ⟨C, hb, -, hC⟩ := jetAt_uniform b (· ∈ t) (fun _ => k) g f (fun _ => x) h
  refine ⟨hd, Budget.Bound.trans (.of_le ?_ ?_) (hb.mul_left .rfl)⟩
  · exact .of_forall (integral_nonneg fun _ => jnorm_nonneg ..)
  · filter_upwards [hd, ht, hg, hC] with i hd ht hg hC
    rw [← integral_const_mul]
    exact integral_mono_ae hd.integrable_jnorm (hg.abs.const_mul _) (ht.mono fun a ha => (hC a ha).2)

theorem of_local
    (hm : Ev (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun a => f a y) μ))
    (hs : Ev (s ∈ 𝓝 x)) (ht : Ev (∀ᵐ a ∂μ, a ∈ t))
    (hg : Ev (Integrable g μ))
    (h : ∀ (a : Hy α) (y : Hy E), Ev (a ∈ t) → Ev (y ∈ s) → JetAt b k (g a) (f a) y) :
    JetLoad b k (∫ a, |g a| ∂μ) μ f x := by
  refine of_center ?_ ht hg (fun _ ha => h _ x ha (hs.mono mem_of_mem_nhds))
  obtain ⟨C, -, -, hC⟩ := jetAt_uniform b
    (fun z : α × E => z.1 ∈ t ∧ z.2 ∈ s) (fun _ => k)
    (fun z => g z.1) (fun z => f z.1) Prod.snd (fun z hz => h z.1 z.2 hz.left hz.right)
  filter_upwards [hm, hs, ht, hg, hC] with i hm hs ht hg hC
  exact ⟨hm, s, hs, fun a => C * |g a|, hg.abs.const_mul _,
    ht.mono fun a ha y hy => hC (a, y) ⟨ha, hy⟩⟩

theorem of_finite
    (hm : Ev (∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun a => f a y) μ))
    (hs : Ev (s ∈ 𝓝 x)) (ht : Ev (∀ᵐ a ∂μ, a ∈ t))
    (hμ : Ev (IsFiniteMeasure μ))
    (h : ∀ (a : Hy α) (y : Hy E), Ev (a ∈ t) → Ev (y ∈ s) → JetAt b k A (f a) y) :
    JetLoad b k (μ.real Set.univ * A) μ f x := by
  refine (of_local (g := fun _ => A) hm hs ht (hμ.mono fun _ => integrable_const _) h).mono ?_
  simp only [integral_const, smul_eq_mul]
  exact Budget.Bound.rfl.mul (.of_abs_le (.of_forall (abs_abs A).le))

end JetLoad
end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
