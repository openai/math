module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# An integral estimate with two weights

Suppose a compact family of changes of variable transports μ to ν.
Assume positive weights on both sides that are reciprocal along
the graph and have bounded average over the parameter. This gives
an average bound on an inner-product integral.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MeasureTheory

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace S] [SecondCountableTopology S]
  {d : Measure S} {μ ν : Measure X} [IsFiniteMeasure d] [SFinite μ] [SFinite ν]
  {C : ℝ}

lemma energy (J : S → X → ℝ)
    (c : Continuous (Function.uncurry J))
    (pos : ∀ s x, 0 < J s x) (avg : ∀ x, ∫ s, J s x ∂d = C)
    (f : X → ℂ) (cf : Continuous f) (i : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    Integrable (fun p : S × X => J p.1 p.2 * ‖f p.2‖ ^ 2) (d.prod μ) ∧
    (∫ s, ∫ x, J s x * ‖f x‖ ^ 2 ∂μ ∂d) = C * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : Integrable (fun p : S × X => J p.1 p.2 * ‖f p.2‖ ^ 2) (d.prod μ) := by
    rw [integrable_prod_iff']
    · constructor
      · refine .of_forall fun x => Continuous.integrable_of_hasCompactSupport ?_
          (HasCompactSupport.of_compactSpace _)
        dsimp only
        exact (c.comp (continuous_id.prodMk continuous_const)).mul continuous_const
      · refine (i.const_mul C).congr (.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (pos _ _), abs_of_nonneg (sq_nonneg ‖f x‖),
          integral_mul_const, avg]
    · exact (c.mul ((cf.comp continuous_snd).norm.pow 2)).aestronglyMeasurable
  refine ⟨h,?_⟩
  rw [integral_integral_swap h]
  simp only [integral_mul_const, avg, integral_const_mul]

open scoped InnerProductSpace

private lemma two_weight {A B : ℝ} (p : 0 < A) (h : A * B = 1) (x y : ℂ) :
    ‖⟪x,y⟫_ℂ‖ ≤ A * ‖x‖ ^ 2 + B * ‖y‖ ^ 2 := by
  refine (norm_inner_le_norm ..).trans ?_
  rw [← mul_le_mul_iff_right₀ p, mul_add, ← mul_assoc A B, h]
  nlinarith [sq_nonneg (A * ‖x‖ - ‖y‖), show 0 ≤ A * ‖x‖ * ‖y‖ by positivity]

public lemma weighted_bound (r : S → X → X) (change : ∀ s, MeasurePreserving (r s) μ ν)
    (J K : S → X → ℝ)
    (cj : Continuous (Function.uncurry J))
    (ck : Continuous (Function.uncurry K))
    (pj : ∀ s x, 0 < J s x) (pk : ∀ s x, 0 < K s x)
    (aj : ∀ x, ∫ s, J s x ∂d = C)
    (ak : ∀ x, ∫ s, K s x ∂d = C)
    (recip : ∀ s x, J s x * K s (r s x) = 1)
    (f g : X → ℂ) (cf : Continuous f) (cg : Continuous g)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) μ) (hk : Integrable (fun x => ‖g x‖ ^ 2) ν) :
    (∫ s, ‖∫ x, ⟪f x, g (r s x)⟫_ℂ ∂μ‖ ∂d) ≤
      C * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂ν) := by
  obtain ⟨i,e⟩ := energy J cj pj aj f cf hi
  obtain ⟨k,b⟩ := energy K ck pk ak g cg hk
  have i' := i.integral_prod_left
  have k' := k.integral_prod_left
  dsimp only at i' k'
  rw [mul_add, ← e, ← b, ← integral_add i' k']
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i'.add k') ?_
  filter_upwards [i.prod_right_ae, k.prod_right_ae] with s a h
  have m := change s
  have t := (m.integrable_comp h.aestronglyMeasurable).mpr h
  simp only [Function.comp_def] at t
  rw [← m.map_eq] at h ⊢
  rw [integral_map m.measurable.aemeasurable h.aestronglyMeasurable, ← integral_add a t]
  exact norm_integral_le_of_norm_le (a.add t)
    (.of_forall fun x => two_weight (pj s x) (recip s x) ..)

end OAI.NumberTheory.Langlands.Arch.Spherical
