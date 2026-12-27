module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Gram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Broad
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing

/-!
# Pathwise Gaussian law on lifted scores

Combine the planar determination and grading argument (`Models`) with
the dyadic spread property. Whenever in each factor the input family
is flat, every positive combination lifts to the correct Gaussian;
hence the lifted family is `Coherent` for this joint Gaussian law.
Use `Score.posSemidef_expect` for existence of the law.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open SharedCat P2 Score MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {I : Type*} [Fintype I]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*}

/-- Generated pairs of primary tuples and Gaussian random variables. -/
private inductive Combo (f : ι → I → Score L) (X : ι → Ω → ℝ) :
    (I → Score L) → (Ω → ℝ) → Prop
  | zero : Combo f X 0 0
  | var (j : ι) : Combo f X (f j) (X j)
  | add {u v U V} : Combo f X u U → Combo f X v V → Combo f X (u+v) (U+V)
  | scale {u U} : Combo f X u U → ∀ {a : ℝ}, 0 ≤ a →
      Combo f X (fun i => (u i).scale a) (a • U)

namespace Combo

variable {f : ι → I → Score L} {X : ι → Ω → ℝ} {u v : I → Score L} {U V : Ω → ℝ}

section
omit [Fintype I]
section
omit [MeasurableSpace Ω]

private theorem l2 (hu : Combo f X u U) (h : ∀ j i, (f j i).L2) :
    ∀ i, (u i).L2 := by
  induction hu with
  | zero => exact fun _ => .zero
  | var => exact h _
  | add _ _ p q => exact fun i => (p i).add (q i)
  | scale _ _ p => exact fun i => (p i).scale _

private theorem run (hu : Combo f X u U) {i : I}
    {s : Set L} (hs : IsFlatSet s) (hc : IsClosed s) (hr : ∀ j, RunsIn s (f j i)) :
    RunsIn s (u i) := by
  induction hu with
  | zero => exact hs.zero
  | var => exact hr _
  | add _ _ p q => exact hs.add hc p q
  | scale _ _ p => exact hs.scale p _

private theorem linear (hu : Combo f X u U) :
    ∃ p : (ι → ℝ) →L[ℝ] ℝ, Measurable p ∧ U = p ∘ (fun ω j => X j ω) := by
  induction hu with
  | zero => exact ⟨0,measurable_const,rfl⟩
  | var j => exact ⟨ContinuousLinearMap.proj j,measurable_pi_apply j,rfl⟩
  | add _ _ a b =>
    obtain ⟨p,h,rfl⟩ := a
    obtain ⟨q,k,rfl⟩ := b
    exact ⟨p+q,h.add k,rfl⟩
  | @scale u U _ c _ a =>
    obtain ⟨p,h,rfl⟩ := a
    exact ⟨c • p,h.const_smul c,rfl⟩

end

private theorem gaussian (hu : Combo f X u U)
    (hX : HasGaussianLaw (fun ω j => X j ω) μ) : HasGaussianLaw U μ := by
  obtain ⟨p,h,rfl⟩ := hu.linear
  exact hX.map_of_measurable p h

private theorem centered (hu : Combo f X u U)
    (hX : HasGaussianLaw (fun ω j => X j ω) μ) (hm : ∀ j, μ[X j] = 0) :
    μ[U] = 0 := by
  induction hu with
  | zero => simp
  | var => exact hm _
  | add p q a b => rw [integral_add' (p.gaussian hX).integrable (q.gaussian hX).integrable,a,b,add_zero]
  | scale _ _ a => simp [integral_const_mul,a]

end

private theorem cov_left (hL : ∀ j i, (f j i).L2) (hf : ∀ i, Flat (fun j => f j i))
    (hX : HasGaussianLaw (fun ω j => X j ω) μ)
    (hu : Combo f X u U) (hv : Combo f X v V)
    (h : ∀ j, cov[X j,V; μ] = 𝔼 i, (f j i).inner (v i)) :
    cov[U,V; μ] = 𝔼 i, (u i).inner (v i) := by
  have := hX.isProbabilityMeasure
  induction hu with
  | zero => simp
  | var => exact h _
  | scale _ ht a =>
    rw [covariance_smul_left,a,Finset.mul_expect]
    simp [scale_inner _ _ ht]
  | add p q a b =>
    rw [covariance_add_left (p.gaussian hX).memLp_two (q.gaussian hX).memLp_two
      (hv.gaussian hX).memLp_two,a,b]
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl (fun i _ => ?_)
    obtain ⟨s,hs,hc,hr⟩ := (hf i).closed
    exact (hs.add_inner (p.run hs hc hr) (q.run hs hc hr) (hv.run hs hc hr)
      (p.l2 hL i) (q.l2 hL i) (hv.l2 hL i)).symm

private theorem variance (hu : Combo f X u U)
    (hL : ∀ j i, (f j i).L2) (hf : ∀ i, Flat (fun j => f j i))
    (hX : HasGaussianLaw (fun ω j => X j ω) μ)
    (h : ∀ j k, cov[X j,X k; μ] = 𝔼 i, (f j i).inner (f k i)) :
    Var[U; μ] = 𝔼 i, (u i).inner (u i) := by
  rw [← covariance_self (hu.gaussian hX).aemeasurable]
  refine cov_left hL hf hX hu hu (fun j => ?_)
  rw [covariance_comm, cov_left hL hf hX hu (.var j) (fun k => h k j)]
  exact Finset.expect_congr rfl (fun _ _ => inner_comm ..)

end Combo

variable {K : Type*} [CompleteLattice K] [MetricSpace K] [LengthLattice K] [CompleteSpace K]
variable {F : (I → Score L) → Score K}

/-- Every path of level grades agrees with a single joint Gaussian law. -/
theorem Spreads.coherent (H : Spreads F)
    (f : ι → I → Score L) (hL : ∀ j i, (f j i).L2)
    (hf : ∀ i, Flat (fun j => f j i))
    (X : ι → Ω → ℝ) (hX : HasGaussianLaw (fun ω j => X j ω) μ)
    (hm : ∀ j, μ[X j] = 0)
    (hc : ∀ j k, cov[X j,X k; μ] = 𝔼 i, (f j i).inner (f k i)) :
    Coherent (fun j => F (f j)) X μ := by
  have := hX.isProbabilityMeasure
  let R (g : Score K) (U : Ω → ℝ) :=
    ∃ u, Combo f X u U ∧ F u = g
  refine Models.coherent (R := R) ?_ (fun j => ⟨_,.var j,rfl⟩)
  constructor
  · refine ⟨_,.zero,?_⟩
    simpa only [scale_zero] using! H.map_scale 0 0 (fun _ => .zero) le_rfl
  · rintro _ _ _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact ⟨_,p.add q,H.map_add _ _ (p.l2 hL) (q.l2 hL)⟩
  · rintro _ _ ⟨_,p,rfl⟩ t ht
    exact ⟨_,p.scale ht,H.map_scale _ t (p.l2 hL) ht⟩
  · rintro _ _ ⟨_,p,rfl⟩
    exact (p.gaussian hX).aemeasurable
  · rintro _ U ⟨_,p,rfl⟩ t
    change Integrable ((fun x => Real.exp (t*x)) ∘ U) μ
    rw [← integrable_map_measure (by fun_prop) (p.gaussian hX).aemeasurable,
      (p.gaussian hX).map_eq_gaussianReal]
    exact integrable_exp_mul_gaussianReal _
  · rintro _ _ ⟨_,p,rfl⟩
    rw [H.law_gaussian _ (p.l2 hL), (p.gaussian hX).map_eq_gaussianReal,
      p.centered hX hm, p.variance hL hf hX hc]

theorem Broad.coherent {G : Score L → Score K} (H : Broad G)
    (f : ι → Score L) (hL : ∀ j, (f j).L2) (hf : Flat f)
    (X : ι → Ω → ℝ) (hX : HasGaussianLaw (fun ω j => X j ω) μ)
    (hm : ∀ j, μ[X j] = 0)
    (hc : ∀ j k, cov[X j,X k; μ] = (f j).inner (f k)) :
    Coherent (fun j => G (f j)) X μ := by
  obtain ⟨F,e,h⟩ := H 0
  rw [← show (fun j => F (fun _ => f j)) = _ from funext (fun j => e _ (hL j))]
  exact h.coherent (fun j _ => f j) (fun j _ => hL j) (fun _ => hf) X hX hm
    (fun j k => by simpa using hc j k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob
