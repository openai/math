module
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Compact: normalized means; differentiating with compact parameters
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory

namespace BSD.P7.MON.Compact


variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def whole (A : Type*) [Group A] [TopologicalSpace A] [CompactSpace A] :
    TopologicalSpace.PositiveCompacts A :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private abbrev haar [MeasurableSpace A] [BorelSpace A] : Measure A :=
  Measure.haarMeasure (whole A)

private theorem prob [MeasurableSpace A] [BorelSpace A] :
    IsProbabilityMeasure (haar (A := A)) :=
  ⟨Measure.haarMeasure_self (K₀ := whole A)⟩

attribute [local instance] prob

private theorem unique [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    haar = μ :=
  (Measure.haarMeasure_eq_iff (whole A) μ).mpr measure_univ

/-- Integral against probability Haar measure. -/
def mean (f : A → W) : W :=
  letI := borel A
  letI : BorelSpace A := ⟨rfl⟩
  ∫ x, f x ∂haar

lemma mean_eq [SecondCountableTopology A] [s : MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] (f : A → W) :
    mean f = ∫ x, f x ∂μ := by
  rw [← unique μ]
  have h : s = borel A := BorelSpace.measurable_eq
  subst s
  rfl

lemma mean_congr {f g : A → W} (h : ∀ x, f x = g x) : mean f = mean g :=
  congrArg mean (funext h)

lemma mean_zero : mean (fun _ : A => (0 : W)) = 0 := by simp [mean]

lemma mean_const [CompleteSpace W] (w : W) : mean (fun _ : A => w) = w := by
  borelize A
  change ∫ _x : A, w ∂haar = w
  simp

private theorem int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : Type*} [NormedAddCommGroup F] {f : X → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma mean_add {f g : A → W} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x + g x) = mean f + mean g := by
  borelize A
  exact integral_add (μ := haar) (int hf) (int hg)

lemma mean_sub {f g : A → W} (hf : Continuous f) (hg : Continuous g) :
    mean (fun x => f x - g x) = mean f - mean g := by
  borelize A
  exact integral_sub (μ := haar) (int hf) (int hg)

lemma mean_sum {ι : Type*} {s : Finset ι} {f : ι → A → W}
    (h : ∀ i ∈ s, Continuous (f i)) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  borelize A
  exact integral_finsetSum _ fun i hi => int (h i hi)

lemma mean_mul (c : ℂ) (f : A → ℂ) : mean (fun x => c * f x) = c * mean f := by
  borelize A
  exact integral_const_mul c f

lemma mean_mul' (f : A → ℂ) (c : ℂ) : mean (fun x => f x * c) = mean f * c := by
  borelize A
  exact integral_mul_const c f

lemma mean_re {f : A → ℂ} (hf : Continuous f) : mean (fun x => (f x).re) = (mean f).re := by
  borelize A
  exact integral_re (μ := haar) (int hf)

lemma mean_ofReal (f : A → ℝ) : mean (fun x => (f x : ℂ)) = mean f := by
  borelize A
  exact integral_complex_ofReal

lemma mean_pos {f : A → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) {x : A} (hx : 0 < f x) : 0 < mean f := by
  borelize A
  exact integral_pos_of_integrable_nonneg_nonzero (μ := haar) hf (int hf) hn hx.ne'

lemma mean_left (f : A → W) (y : A) : mean (fun x => f (y * x)) = mean f := by
  borelize A
  exact integral_mul_left_eq_self f y

lemma mean_right [SecondCountableTopology A] (f : A → W) (y : A) :
    mean (fun x => f (x * y)) = mean f := by
  borelize A
  let : Measure.IsMulRightInvariant (haar (A := A)) := ⟨fun z => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := haar)
      (continuous_mul_const z).measurable.aemeasurable).mpr inferInstance
    exact (unique _).symm⟩
  exact integral_mul_right_eq_self f y

section
variable {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]

lemma mean_swap [SecondCountableTopology B] {f : A → B → W}
    (h : Continuous (Function.uncurry f)) :
    mean (fun a => mean (f a)) = mean (fun b => mean (fun a => f a b)) := by
  borelize A B
  exact integral_integral_swap (μ := haar) (ν := haar) (int h)

lemma mean_equiv [CompleteSpace W] [SecondCountableTopology A] [SecondCountableTopology B]
    (e : A ≃ₜ* B) {f : B → W} (hf : Continuous f) :
    mean (fun a => f (e a)) = mean f := by
  have h := mean_swap (f := fun a b => f (e a * b))
    (hf.comp (((map_continuous e).comp continuous_fst).mul continuous_snd))
  have h' (b) : mean (fun a => f (e a * b)) = mean (fun a => f (e a)) := by
    obtain ⟨a, rfl⟩ := e.surjective b
    simp_rw [← map_mul]
    exact mean_right (fun z => f (e z)) a
  rw [mean_congr h', mean_const, mean_congr (fun a => mean_left f (e a)), mean_const] at h
  exact h.symm

end

lemma mean_bound {f : A → W} {C : ℝ} (h : ∀ a, ‖f a‖ ≤ C) : ‖mean f‖ ≤ C := by
  borelize A
  have hh := norm_integral_le_of_norm_le_const (μ := haar) (Eventually.of_forall h)
  rw [probReal_univ, mul_one] at hh
  exact hh

@[fun_prop] lemma continuous_mean {X : Type*} [TopologicalSpace X] {F : X → A → W}
    (h : Continuous (fun p : X × A => F p.1 p.2)) :
    Continuous (fun x => mean (F x)) := by
  have hc : Continuous (fun f : C(A, W) => mean f) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro f g
    rw [dist_eq_norm, ← mean_sub f.continuous g.continuous, NNReal.coe_one, one_mul]
    apply mean_bound
    intro a
    exact (dist_eq_norm (f a) (g a)) ▸ ContinuousMap.dist_apply_le_dist a
  exact hc.comp (ContinuousMap.curry ⟨_, h⟩).continuous

lemma mean_deriv (F D : ℝ → A → W)
    (cf : ∀ s, Continuous (F s))
    (cd : Continuous (fun p : ℝ × A => D p.1 p.2))
    (h : ∀ s a, HasDerivAt (fun t => F t a) (D s a) s) (x : ℝ) :
    HasDerivAt (fun t => mean (F t)) (mean (D x)) x := by
  borelize A
  obtain ⟨C, b⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn
    cd.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haar)
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall (fun s => (int (cf s)).aestronglyMeasurable))
    (int (cf x))
    (F' := D) (int (cd.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (bound := fun _ => C) (Eventually.of_forall (fun a t ht => b (t, a) ⟨ht, trivial⟩))
    (integrable_const C) (Eventually.of_forall fun a t _ => h t a)).2

lemma mean_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (F : X → A → W) (D : X → A → X →L[ℝ] W)
    (cf : ∀ s, Continuous (F s))
    (cd : Continuous (fun p : X × A => D p.1 p.2))
    (h : ∀ s a, HasFDerivAt (fun t => F t a) (D s a) s) (x : X) :
    HasFDerivAt (fun t => mean (F t)) (mean (D x)) x := by
  borelize A
  obtain ⟨C, b⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn
    cd.continuousOn
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := haar)
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall (fun s => (int (cf s)).aestronglyMeasurable))
    (int (cf x))
    (F' := D) (int (cd.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (bound := fun _ => C) (Eventually.of_forall (fun a t ht => b (t, a) ⟨ht, trivial⟩))
    (integrable_const C) (Eventually.of_forall fun a t _ => h t a)

/-- Differentiate along a one-parameter group and take the mean. -/
lemma mean_deriv_zero [SecondCountableTopology A]
    (w : ℝ → A) (aw : ∀ s t, w (s + t) = w s * w t) (cw : Continuous w)
    (f : A → W) (cf : Continuous f) {d : A → W} (cd : Continuous d)
    (der : ∀ a, HasDerivAt (fun t => f (a * w t)) (d a) 0) :
    mean d = 0 := by
  have h (s : ℝ) (a : A) : HasDerivAt (fun t => f (a * w t)) (d (a * w s)) s := by
    have aux : HasDerivAt (fun t => f (a * w s * w t)) (d (a * w s)) ((fun t => t - s) s) := by
      simpa using der (a * w s)
    simpa only [Function.comp_def, mul_assoc, ← aw, add_sub_cancel, one_smul] using
      aux.scomp (h := fun t => t - s) s ((hasDerivAt_id' s).sub_const s)
  have main := mean_deriv (fun t a => f (a * w t)) (fun t a => d (a * w t))
    (fun _ => cf.comp (continuous_mul_const _))
    (cd.comp (continuous_snd.mul (cw.comp continuous_fst))) h 0
  simp_rw [mean_right] at main
  exact main.unique (hasDerivAt_const ..)

variable {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]

/-- A continuous function on a product with zero average. -/
structure Null (f : A → B → ℂ) : Prop where
  cont : Continuous (fun p : A × B => f p.1 p.2)
  zero : mean (fun a => mean (f a)) = 0

namespace Null

variable {f g : A → B → ℂ}

lemma of_right (h : Continuous (fun p : A × B => f p.1 p.2)) (d : ∀ a, mean (f a) = 0) :
    Null f :=
  ⟨h, by rw [mean_congr d, mean_zero]⟩

lemma of_left [SecondCountableTopology B]
    (h : Continuous (fun p : A × B => f p.1 p.2))
    (d : ∀ b, mean (fun a => f a b) = 0) : Null f :=
  ⟨h, by rw [mean_swap h, mean_congr d, mean_zero]⟩

lemma congr (h : Null f) (e : ∀ a b, f a b = g a b) : Null g := by
  rwa [← show f = g from funext₂ e]

lemma slice (h : Null f) (a : A) : Continuous (f a) :=
  h.cont.comp (continuous_const.prodMk continuous_id)

lemma add (hf : Null f) (hg : Null g) : Null (fun a b => f a b + g a b) := by
  refine ⟨hf.cont.add hg.cont, ?_⟩
  rw [mean_congr (fun a => mean_add (hf.slice a) (hg.slice a)),
    mean_add (continuous_mean hf.cont) (continuous_mean hg.cont), hf.zero, hg.zero, add_zero]

lemma mul (h : Null f) (c : ℂ) : Null (fun a b => c * f a b) := by
  refine ⟨continuous_const.mul h.cont, ?_⟩
  rw [mean_congr (fun a => mean_mul c (f a)), mean_mul, h.zero, mul_zero]

lemma sum {ι : Type*} {s : Finset ι} {F : ι → A → B → ℂ}
    (h : ∀ i ∈ s, Null (F i)) : Null (fun a b => ∑ i ∈ s, F i a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact of_right continuous_const (fun _ => mean_zero)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Null
