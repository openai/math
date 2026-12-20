module
public import OAI.NumberTheory.BSD.C05.Gauss.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Centered Gaussian laws

Second-moment formulas characterize centered Gaussian laws.
We restrict to finite dimensions.
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

section centered

/-- Zero mean. Intended for Tame laws, so av here agrees with integral. -/
class Centered {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (μ : Measure E) : Prop where
  av_id : av μ (fun x => x) = 0

theorem Centered.linear {E V : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (μ : Measure E) [Centered μ] (L : E →ₗ[ℝ] V) :
    av μ (fun x => L x) = 0 := by
  rw [av_lm, Centered.av_id, map_zero]

instance (v : NNReal) : Centered (gaussianReal 0 v) :=
  ⟨by rw [Slow.id.av_eq, integral_id_gaussianReal]⟩

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

instance (μ : Measure E) (ν : Measure F) [IsGaussian μ] [IsGaussian ν]
    [Centered μ] [Centered ν] : Centered (μ.prod ν) := by
  constructor
  apply Prod.ext
  · rw [av_fst]
    exact (av_comp measurePreserving_fst (fun x => x)).trans Centered.av_id
  · rw [av_snd]
    exact (av_comp measurePreserving_snd (fun x => x)).trans Centered.av_id

instance {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
    (μ : ∀ i, Measure (V i)) [∀ i, IsGaussian (μ i)] [∀ i, Centered (μ i)] :
    Centered (Measure.pi μ) := by
  constructor
  funext i
  rw [av_apply]
  exact (av_comp (measurePreserving_eval μ i) (fun x => x)).trans Centered.av_id

instance (ι : Type*) [Fintype ι] : Centered (white ι) := by unfold white; infer_instance

omit [FiniteDimensional ℝ F] in
theorem isGaussian_map_lm {μ : Measure E} [IsGaussian μ] (L : E →ₗ[ℝ] F) :
    IsGaussian (μ.map L) :=
  isGaussian_map L.toContinuousLinearMap

attribute [local instance] isGaussian_map_lm

instance {μ : Measure E} [IsGaussian μ] [Centered μ] (L : E →ₗ[ℝ] F) :
    Centered (μ.map L) := by
  have h : MeasurePreserving L μ (μ.map L) := ⟨(Slow.lm L).measurable, rfl⟩
  exact ⟨(av_comp h (fun x => x)).symm.trans (Centered.linear μ L)⟩

end centered

attribute [local instance] isGaussian_map_lm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {μ : Measure E} [IsGaussian μ] [Centered μ]

theorem gaussian_real (μ : Measure E) [IsGaussian μ] [Centered μ] (l : E →ₗ[ℝ] ℝ) :
    MeasurePreserving l μ (gaussianReal 0 (av μ (fun x => l x ^ 2)).toNNReal) := by
  have hl := Slow.lm l
  have hm : ∫ x, l x ∂μ = 0 := by rw [← hl.av_eq, Centered.linear]
  have hv : variance l μ = av μ (fun x => l x ^ 2) :=
    (variance_of_integral_eq_zero hl.measurable.aemeasurable hm).trans (hl.pow 2).av_eq.symm
  exact ⟨hl.measurable, show μ.map l = _ from by
    rw [← hv]
    calc
      _ = gaussianReal (∫ x, l x ∂μ) (variance l μ).toNNReal :=
        IsGaussian.map_eq_gaussianReal l.toContinuousLinearMap
      _ = _ := by rw [hm]⟩

theorem gaussian_ext {ν : Measure E} [IsGaussian ν] [Centered ν]
    (h : ∀ l : E →ₗ[ℝ] ℝ, av μ (fun x => l x ^ 2) = av ν (fun x => l x ^ 2)) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext l
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  change charFun (μ.map l.toLinearMap) 1 = charFun (ν.map l.toLinearMap) 1
  rw [(gaussian_real _ _).map_eq, (gaussian_real ν _).map_eq, h]

theorem gaussian_identDistrib {ν : Measure F} [IsGaussian ν] [Centered ν]
    (A : E →ₗ[ℝ] V) (B : F →ₗ[ℝ] V)
    (h : ∀ l : V →ₗ[ℝ] ℝ, av μ (fun x => l (A x) ^ 2) = av ν (fun x => l (B x) ^ 2)) :
    IdentDistrib A B μ ν := by
  have ha : MeasurePreserving A μ (μ.map A) := ⟨(Slow.lm A).measurable, rfl⟩
  have hb : MeasurePreserving B ν (ν.map B) := ⟨(Slow.lm B).measurable, rfl⟩
  refine ⟨ha.measurable.aemeasurable, hb.measurable.aemeasurable, gaussian_ext (fun l => ?_)⟩
  rw [← av_comp ha _, ← av_comp hb _, h]

theorem gaussian_mp {ν : Measure F} [IsGaussian ν] [Centered ν] (A : E →ₗ[ℝ] F)
    (h : ∀ l : F →ₗ[ℝ] ℝ, av μ (fun x => l (A x) ^ 2) = av ν (fun x => l x ^ 2)) :
    MeasurePreserving A μ ν :=
  ⟨(Slow.lm A).measurable, (gaussian_identDistrib A LinearMap.id h).map_eq.trans Measure.map_id⟩

theorem covariance_linear (l r : E →ₗ[ℝ] ℝ) :
    covariance l r μ = av μ (fun x => l x * r x) := by
  unfold covariance
  simp only [← (Slow.lm l).av_eq, ← (Slow.lm r).av_eq, Centered.linear, sub_zero]
  exact ((Slow.lm l).mul (Slow.lm r)).av_eq.symm

theorem gaussian_indep (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] V)
    (h : ∀ (l : F →ₗ[ℝ] ℝ) (r : V →ₗ[ℝ] ℝ), av μ (fun x => l (A x) * r (B x)) = 0) :
    IndepFun A B μ := by
  have hab : HasGaussianLaw (fun x => (A x, B x)) μ :=
    ⟨(A.prod B).continuous_of_finiteDimensional.aemeasurable, isGaussian_map_lm (A.prod B)⟩
  exact hab.indepFun_of_covariance_strongDual fun l r =>
    (covariance_linear (l.toLinearMap.comp A) (r.toLinearMap.comp B)).trans
      (h l.toLinearMap r.toLinearMap)

end OAI.NumberTheory.BSD
