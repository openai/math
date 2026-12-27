module
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Convex.Integral

/-!
# Rotation

Pisier convexity argument for Gaussian concentration, and moments of
a scalar Gaussian.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal
open scoped Topology

section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {f g : α → ℝ}

def AllLp (μ : Measure α) (f : α → ℝ) : Prop :=
  ∀ p, p ≠ ∞ → MemLp f p μ

theorem AllLp.sub (h : AllLp μ f) (k : AllLp μ g) : AllLp μ fun x => f x - g x :=
  fun p l => (h p l).sub (k p l)

theorem AllLp.mul (h : AllLp μ f) (k : AllLp μ g) : AllLp μ fun x => f x * g x := by
  intro p l
  have : ENNReal.HolderTriple (p*2) (p*2) p :=
    ⟨by rw [ENNReal.mul_inv, ← div_eq_mul_inv, ENNReal.add_halves]; all_goals simp⟩
  have hp : p * 2 ≠ ∞ := by finiteness
  exact (h _ hp).mul (r := p) (k _ hp)

theorem AllLp.comp {ν : Measure β} {φ : β → α} (h : AllLp μ f)
    (hp : MeasurePreserving φ ν μ) : AllLp ν fun x => f (φ x) :=
  fun p l => (h p l).comp_measurePreserving hp

theorem allLp_sum {ι : Type*} [Fintype ι] {f : ι → α → ℝ} (h : ∀ i, AllLp μ (f i)) :
    AllLp μ fun x => ∑ i, f i x :=
  fun p l => memLp_finsetSum _ fun i _ => h i p l

variable [IsFiniteMeasure μ]

theorem allLp_const (c : ℝ) : AllLp μ fun _ => c := fun _ _ => memLp_const _

theorem AllLp.pow (h : AllLp μ f) (n : ℕ) : AllLp μ fun x => f x ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact allLp_const _
  | succ _ ih =>
    simp only [pow_succ]
    exact ih.mul h

theorem allLp_prod {ι : Type*} {f : ι → α → ℝ} (h : ∀ i, AllLp μ (f i)) (s : Finset ι) :
    AllLp μ fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using allLp_const (μ := μ) 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem AllLp.integrable (h : AllLp μ f) : Integrable f μ :=
  (h 1 (by simp)).integrable le_rfl
end


section
variable {α : Type*} [MeasurableSpace α]
  {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {m : ℕ}

private lemma jensen (hm : Even m) (hf : Integrable f μ)
    (hi : Integrable (fun x => f x ^ m) μ) :
    (∫ x, f x ∂μ)^m ≤ ∫ x, f x ^ m ∂μ :=
  hm.convexOn_pow.map_integral_le (by fun_prop) isClosed_univ (by simp) hf hi

private lemma symmetrize (hm : Even m) (hf : AllLp μ f) :
    (∫ x, (f x - (∫ y, f y ∂μ)) ^ m ∂μ) ≤
      ∫ z, (f z.1 - f z.2)^m ∂μ.prod μ := by
  have hi := (((hf.comp (measurePreserving_fst (ν := μ))).sub
    (hf.comp measurePreserving_snd)).pow m).integrable
  rw [integral_prod _ hi]
  refine integral_mono ((hf.sub (allLp_const _)).pow m).integrable
    hi.integral_prod_left fun x => ?_
  have h := (allLp_const (f x)).sub hf
  simpa [integral_sub (integrable_const _) hf.integrable] using
    jensen hm h.integrable (h.pow _).integrable
end

open ContinuousLinearMap Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def time := volume.restrict (Ioc (0:ℝ) 1)

private instance : IsProbabilityMeasure time := ⟨by simp [time]⟩

private lemma int_time {g : ℝ → ℝ} (h : Continuous g) :
    Integrable g time := h.integrableOn_Ioc


def Along (f : E → ℝ) (g : E × E → ℝ) : Prop :=
  ∀ (z : E × E) (θ : ℝ),
    HasDerivAt (fun t => f (rotation t z).1) (g (rotation θ z)) θ

variable {m : ℕ} {f : E → ℝ} {g : E × E → ℝ}

private lemma curve (hm : Even m) (hg : Continuous g) (hd : Along f g) (z : E × E) :
    (f z.1 - f z.2)^m ≤ ∫ t, ((π/2) * g (rotation ((π/2) * t) z))^m ∂time := by
  have a : Continuous fun t : ℝ => (π/2) * g (rotation ((π/2)*t) z) := by
    simp only [rotation_apply]
    fun_prop
  have b (t : ℝ) : HasDerivAt (fun s => f (rotation ((π/2)*s) z).1)
      ((π/2) * g (rotation ((π/2)*t) z)) t :=
    (hd z _).scomp t (show HasDerivAt (fun s => (π/2)*s) (π/2) t by
      simpa using (hasDerivAt_id' t).const_mul (π/2))
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => b t)
    (a.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at i
  refine le_trans ?_ (jensen hm (int_time a) (int_time (a.pow m)))
  rw [time,i,← hm.neg_pow (f z.1 - _), neg_sub]
  simp [rotation_apply]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
variable {μ : Measure E} [IsGaussian μ]

theorem allLp_inner (v : E) : AllLp μ fun x => ⟪v,x⟫ :=
  fun p l => (IsGaussian.memLp_id μ p l).const_inner v

/-- Pisier argument. -/
theorem rotation_bound (hm : Even m) (hμ : ∫ x, id x ∂μ = 0)
    (hf : AllLp μ f) (hg : Continuous g) (hl : AllLp (μ.prod μ) g)
    (hd : Along f g) :
    (∫ x, (f x - (∫ y, f y ∂μ))^m ∂μ) ≤
      (π/2)^m * ∫ x, ∫ y, g (x,y)^m ∂μ ∂μ := by
  let h (z) := ((π/2) * g z)^m
  let r (t : ℝ) : E × E → E × E := rotation ((π/2)*t)
  have p (t) : MeasurePreserving (r t) (μ.prod μ) (μ.prod μ) :=
    ⟨by unfold r; fun_prop, IsGaussian.map_rotation_eq_self hμ _⟩
  have l : AllLp (μ.prod μ) h := ((allLp_const _).mul hl).pow m
  have avg (t : ℝ) : (∫ z, h (r t z) ∂μ.prod μ) = ∫ z, h z ∂μ.prod μ := by
    rw [← integral_map (p t).measurable.aemeasurable (by unfold h; fun_prop), (p t).map_eq]
  have hi : Integrable (Function.uncurry (fun t z => h (r t z))) (time.prod (μ.prod μ)) := by
    rw [integrable_prod_iff]
    · refine ⟨.of_forall (fun t => (l.comp (p t)).integrable), ?_⟩
      have pos (z) : 0 ≤ h z := hm.pow_nonneg _
      simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (pos _), avg]
      exact integrable_const _
    · simp only [h, r, rotation_apply]
      fun_prop
  refine (symmetrize hm hf).trans ((integral_mono
    (((hf.comp measurePreserving_fst).sub (hf.comp measurePreserving_snd)).pow m).integrable
    hi.integral_prod_right (curve hm hg hd)).trans ?_)
  change (∫ z, ∫ t, h (r t z) ∂time ∂μ.prod μ) ≤ _
  rw [← integral_integral_swap hi]
  simp_rw [avg]
  rw [integral_const, probReal_univ, one_smul, ← integral_prod _ (hl.pow m).integrable]
  simp_rw [h, mul_pow, integral_const_mul]
  exact le_rfl

/-- Number of pairings of 2k. -/
def pairs : ℕ → ℝ
  | 0 => 1
  | k+1 => (2*k+1) * pairs k

theorem pairs_nonneg (k : ℕ) : 0 ≤ pairs k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [pairs]
    positivity

private theorem mgf_step (v : ℝ) (p : ℝ → ℝ) (n : ℕ)
    (hp : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ℕ∞) p 0)
    (hd : deriv p = fun t => v * (id t * p t)) :
    iteratedDeriv (n+1+1) p 0 = v * ((n+1:ℝ) * iteratedDeriv n p 0) := by
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul _ (contDiffAt_id.mul hp),
    iteratedDeriv_fun_mul contDiffAt_id hp, Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_id]
  · exact fun i _ hi => by simp [iteratedDeriv_id, hi]

theorem moments_gaussianReal (v : ℝ≥0) (k : ℕ) :
    (∫ t : ℝ, t^(2*k) ∂gaussianReal 0 v) = pairs k * (v:ℝ)^k := by
  have h : 0 ∈ interior (integrableExpSet id (gaussianReal 0 v)) :=
    by simp [integrableExpSet_id_gaussianReal]
  refine (iteratedDeriv_mgf_zero h _).symm.trans ?_
  rw [mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, mgf_step v, ih, pairs, pow_succ]
    · push_cast
      ring
    · fun_prop
    · ext x
      refine ((((hasDerivAt_id' x).pow 2).const_mul (v:ℝ)).div_const 2).exp.deriv.trans ?_
      simp
      ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
