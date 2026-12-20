module

public import OAI.NumberTheory.BSD.C05.Grid.Select.Shift.Exp
import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05


namespace Select
variable {E Ω Ω' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {X : Ω → E} {X' : Ω' → E}

open Complex (I)
open Module (Dual)

def cf (μ : Measure Ω) (X : Ω → E) (l : Dual ℝ E) : ℂ :=
  ∫ ω, Complex.exp (l (X ω) * I) ∂μ

lemma analytic_cf (hx : AEStronglyMeasurable X μ) (he : ExpMoment μ X) (a b : Dual ℝ E) :
    AnalyticOnNhd ℝ (fun t : ℝ => cf μ X (a + t • b)) Set.univ := by
  intro t _
  simp only [cf, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  exact (he.clm hx b.toContinuousLinearMap).analytic
    (a.continuous_of_finiteDimensional.comp_aestronglyMeasurable hx).aemeasurable
    (b.continuous_of_finiteDimensional.comp_aestronglyMeasurable hx).aemeasurable t

section Cone
variable {S : Set (Dual ℝ E)}
variable (hzero : (0 : Dual ℝ E) ∈ S)
  (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
  (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ S, t • a ∈ S)
include hzero hadd hsmul

omit [FiniteDimensional ℝ E] in
private lemma sub_decomp (l : Dual ℝ E) (hl : l ∈ Submodule.span ℝ S) :
    ∃ a ∈ S, ∃ b ∈ S, l = a - b := by
  induction hl using Submodule.span_induction with
  | mem l h => exact ⟨l, h, 0, hzero, (sub_zero _).symm⟩
  | zero => exact ⟨0, hzero, 0, hzero, (sub_zero _).symm⟩
  | add _ _ _ _ h k =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a', ha', b', hb', rfl⟩ := k
    exact ⟨_, hadd a ha a' ha', _, hadd b hb b' hb', by abel⟩
  | smul t _ _ h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases le_total 0 t with ht | ht
    · exact ⟨_, hsmul _ ht a ha, _, hsmul _ ht b hb, smul_sub ..⟩
    · have hn := hsmul _ (neg_nonneg.mpr ht)
      exact ⟨_, hn b hb, _, hn a ha, by erw [← smul_sub, neg_smul, ← smul_neg, neg_sub]⟩

variable (hx : AEStronglyMeasurable X μ) (hx' : AEStronglyMeasurable X' μ')
  (he : ExpMoment μ X) (he' : ExpMoment μ' X')
  (h : ∀ l ∈ S, cf μ X l = cf μ' X' l)
include hx hx' he he' h

lemma cf_eq_of_cone (l : Dual ℝ E) (hl : l ∈ Submodule.span ℝ S) :
    cf μ X l = cf μ' X' l := by
  obtain ⟨a, ha, b, hb, rfl⟩ := sub_decomp hzero hadd hsmul l hl
  have eq := (analytic_cf hx he a b).eq_of_eventuallyEq (analytic_cf hx' he' a b)
    (show _ =ᶠ[𝓝 (1:ℝ)] _ from (eventually_ge_nhds zero_lt_one).mono
      (fun _ ht => h _ (hadd _ ha _ (hsmul _ ht _ hb))))
  have q : a - b = a + (-1 : ℝ) • b := by erw [neg_smul (1:ℝ) b, one_smul, sub_eq_add_neg]
  rw [q]; exact congrFun eq (-1)

end Cone

private lemma proj_dual (W : Submodule ℝ (Dual ℝ E)) :
    ∃ P : E →ₗ[ℝ] E, (∀ l, P.dualMap l ∈ W) ∧ (∀ l ∈ W, P.dualMap l = l) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (V' := W) (p := W) (LinearMap.id : W →ₗ[ℝ] W)
  let q := W.subtype.comp g
  let e := Module.evalEquiv ℝ E
  let P := e.symm.toLinearMap ∘ₗ q.dualMap ∘ₗ e.toLinearMap
  have hp (l) : P.dualMap l = q l := by
    ext x
    change e (e.symm (q.dualMap (e x))) l = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨P, fun l => hp l ▸ ?_, fun l hl => (hp l).trans ?_⟩
  · exact (g l).property
  · exact congrArg Subtype.val (DFunLike.congr_fun hg ⟨l,hl⟩)

/-- Equality on the dual span suffices to compare tests depending only on S coordinates. -/
lemma integral_eq_of_cf [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hx : AEStronglyMeasurable X μ) (hx' : AEStronglyMeasurable X' μ')
    {S : Set (Dual ℝ E)}
    (h : ∀ l ∈ Submodule.span ℝ S, cf μ X l = cf μ' X' l)
    {f : E → ℝ} (hf : Continuous f)
    (hinv : ∀ x y, (∀ l ∈ S, l x = l y) → f x = f y) :
    ∫ ω, f (X ω) ∂μ = ∫ ω, f (X' ω) ∂μ' := by
  borelize E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨P, hp, hk⟩ := proj_dual (Submodule.span ℝ S)
  have hm : Measurable P := P.continuous_of_finiteDimensional.measurable
  have hm₁ := hm.comp_aemeasurable hx.aemeasurable
  have hm₂ := hm.comp_aemeasurable hx'.aemeasurable
  have dist : μ.map (P ∘ X) = μ'.map (P ∘ X') := by
    refine Measure.ext_of_charFunDual (funext fun l => ?_)
    have hc : Continuous (fun x => Complex.exp (l x * I)) := by fun_prop
    rw [charFunDual_apply, charFunDual_apply, integral_map hm₁ hc.aestronglyMeasurable,
      integral_map hm₂ hc.aestronglyMeasurable]
    exact h _ (hp l.toLinearMap)
  have proj (x) : f (P x) = f x :=
    hinv _ _ (fun l hl => DFunLike.congr_fun (hk l (Submodule.subset_span hl)) x)
  have eq : ∫ ω, f ((P ∘ X) ω) ∂μ = ∫ ω, f ((P ∘ X') ω) ∂μ' := by
    rw [← integral_map hm₁ hf.aestronglyMeasurable, ← integral_map hm₂ hf.aestronglyMeasurable,
      dist]
  simpa only [Function.comp_apply, proj] using eq

end Select
end OAI.NumberTheory.BSD.C05
