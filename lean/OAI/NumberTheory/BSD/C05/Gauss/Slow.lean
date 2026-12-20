module
public import OAI.NumberTheory.BSD.C05.Gauss.SlowBase

/-!
# Slow algebra and fun_prop rules
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD
variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
variable {ι : Type*}

namespace Slow

theorem congr {f g : X → Y} (hf : Slow f) (h : ∀ x, f x = g x) : Slow g := by
  rwa [← funext h]

@[fun_prop] theorem dist {f g : X → Y} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => dist (f x) (g x)) :=
  (of_lipschitz LipschitzWith.dist).comp (hf.prodMk hg)

section additive

variable {E : Type*} [SeminormedAddCommGroup E] {f g : X → E}

@[fun_prop] theorem add (hf : Slow f) (hg : Slow g) : Slow (fun x => f x + g x) :=
  (of_lipschitz (LipschitzWith.prod_fst.add LipschitzWith.prod_snd)).comp (hf.prodMk hg)

@[fun_prop] theorem neg (hf : Slow f) : Slow (fun x => -f x) :=
  (of_lipschitz LipschitzWith.id.neg).comp hf

@[fun_prop] theorem sub (hf : Slow f) (hg : Slow g) : Slow (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem norm (hf : Slow f) : Slow (fun x => ‖f x‖) := by
  simpa only [dist_zero_right] using hf.dist (const 0)

@[fun_prop] theorem sum {s : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ s, Slow (f i)) : Slow (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | @insert i s hi IH =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (IH fun j hj => hf j (Finset.mem_insert_of_mem hj))

end additive

private theorem of_mul_estimate {E F G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    (b : E → F → G) (hc : Continuous (fun x : E × F => b x.1 x.2))
    (h : ∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖)
    {f : X → E} {g : X → F} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => b (f x) (g x)) := by
  refine of_sep_dist 0 (fun x₀ => ?_) (fun s _ => ?_)
  · simp only [dist_zero_right]
    exact ((hf.bd_norm x₀).mul (hg.bd_norm x₀) (fun _ => norm_nonneg _)).mono (fun _ => h ..)
  · exact hc.comp_stronglyMeasurable ((hf.prodMk hg).onSep s)

section ring

variable {R : Type*} [SeminormedRing R] {f g : X → R}

@[fun_prop] theorem mul (hf : Slow f) (hg : Slow g) : Slow (fun x => f x * g x) :=
  of_mul_estimate _ (by fun_prop) norm_mul_le hf hg

@[fun_prop] theorem pow (hf : Slow f) (n : ℕ) : Slow (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (const (X := X) (1 : R))
  | succ n IH => simp only [pow_succ]; exact IH.mul hf

end ring

section scalar

variable {f g : X → ℝ}

@[fun_prop] theorem div_const (hf : Slow f) (c : ℝ) : Slow (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

@[fun_prop] theorem abs (hf : Slow f) : Slow (fun x => |f x|) := hf.norm

@[fun_prop] theorem max (hf : Slow f) (hg : Slow g) : Slow (fun x => max (f x) (g x)) :=
  (of_lipschitz lipschitzWith_max).comp (hf.prodMk hg)

@[fun_prop] theorem min (hf : Slow f) (hg : Slow g) : Slow (fun x => min (f x) (g x)) :=
  (of_lipschitz lipschitzWith_min).comp (hf.prodMk hg)

@[fun_prop] theorem sqrt (hf : Slow f) : Slow (fun x => √(f x)) := by
  have hs : Slow Real.sqrt := by
    refine of_continuous Real.continuous_sqrt (id.abs.add (const 1)) ?_
    intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [abs_nonneg x, le_abs_self x]⟩
  exact hs.comp hf

@[fun_prop] theorem dotProduct [Fintype ι] {f g : X → ι → ℝ} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => dotProduct (f x) (g x)) :=
  sum (fun i _ => (hf.eval i).mul (hg.eval i))

end scalar

@[fun_prop] theorem inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : X → E} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => inner ℝ (f x) (g x)) :=
  of_mul_estimate (Inner.inner ℝ) (by fun_prop) (fun x y => norm_inner_le_norm _ _) hf hg

section spaces

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

@[fun_prop] theorem smul {f : X → ℝ} {g : X → E} (hf : Slow f) (hg : Slow g) :
    Slow (fun x => f x • g x) :=
  of_mul_estimate _ (by fun_prop) (fun x y => (norm_smul x y).le) hf hg

@[fun_prop] theorem clm_apply {f : X → E →L[ℝ] F} {g : X → E}
    (hf : Slow f) (hg : Slow g) : Slow (fun x => f x (g x)) :=
  of_mul_estimate (fun f x => f x) (by fun_prop) ContinuousLinearMap.le_opNorm hf hg

@[fun_prop] theorem clm (L : E →L[ℝ] F) : Slow (fun x => L x) :=
  of_lipschitz L.lipschitzWith

@[fun_prop] theorem cle (L : E ≃L[ℝ] F) : Slow (fun x => L x) :=
  clm L.toContinuousLinearMap

@[fun_prop] theorem li (L : E →ₗᵢ[ℝ] F) : Slow (fun x => L x) :=
  of_lipschitz L.isometry.lipschitzWith

@[fun_prop] theorem lie (L : E ≃ₗᵢ[ℝ] F) : Slow (fun x => L x) :=
  of_lipschitz L.isometry.lipschitzWith

end spaces

section finDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]

@[fun_prop] theorem lm (L : E →ₗ[ℝ] G) : Slow (fun x => L x) :=
  clm L.toContinuousLinearMap

@[fun_prop] theorem equiv (L : E ≃ₗ[ℝ] G) : Slow (fun x => L x) :=
  lm L.toLinearMap

@[fun_prop] theorem bilin {f : X → E} {g : X → F} (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (hf : Slow f) (hg : Slow g) : Slow (fun x => B (f x) (g x)) := by
  let L : E →ₗ[ℝ] F →L[ℝ] G := LinearMap.toContinuousLinearMap.toLinearMap.comp B
  exact ((lm L).comp hf).clm_apply hg

@[fun_prop] theorem quad (Q : QuadraticMap ℝ E G) : Slow (fun x => Q x) :=
  (bilin (QuadraticMap.associated Q) id id).congr (Q.associated_eq_self_apply ℝ)

end finDim

section withLp

variable {p : ENNReal} [Fact (1 ≤ p)] [Fintype ι] {V : ι → Type*} [∀ i, PseudoMetricSpace (V i)]

@[fun_prop] theorem ofLp {f : X → PiLp p V} (hf : Slow f) :
    Slow (fun x => (f x).ofLp) :=
  (of_lipschitz (PiLp.lipschitzWith_ofLp p V)).comp hf

@[fun_prop] theorem toLp {f : X → ∀ i, V i} (hf : Slow f) :
    Slow (fun x => WithLp.toLp p (f x)) :=
  (of_lipschitz (PiLp.lipschitzWith_toLp p V)).comp hf

end withLp

end Slow

section continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
  {T : Type*} [TopologicalSpace T]

-- Mark locally with fun_prop as needed.
theorem continuous_lm₂ {f : T → E} {g : T → F} (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => B (f x) (g x)) := by
  let L : E →ₗ[ℝ] F →L[ℝ] G := LinearMap.toContinuousLinearMap.toLinearMap.comp B
  exact (L.continuous_of_finiteDimensional.comp hf).clm_apply hg

theorem continuous_qm (Q : QuadraticMap ℝ E G) : Continuous (fun x => Q x) :=
  (continuous_lm₂ (QuadraticMap.associated Q) continuous_id continuous_id).congr
    (Q.associated_eq_self_apply ℝ)

end continuous

end OAI.NumberTheory.BSD
