module

public import OAI.DifferentialTopology.SmoothApproximation

/-! Quadratic perturbations with independent values at distinct points. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X E S : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

lemma dual_pick {v : E} (e : v ≠ 0) :
    ∃l:E→L[ℝ]ℝ, l v=1:=by
 obtain ⟨l, h⟩ := split_left ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight v)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 (fun _ i => (smul_eq_zero.1 i).resolve_right e)))
 exact ⟨l, (congrArg l (one_smul ℝ v).symm).trans (h 1)⟩

structure PerturbationFamily (n:X→S→L[ℝ] E):Prop where
 smoothAt (x : X) : SmoothAt n x
 prescribesValues (x y z : X) (w : E) :
    ∃ r : S, n x r = w ∧ (x ≠ y → n y r = 0) ∧ (x ≠ z → n z r = 0)
 prescribesDerivative (x : X) {v : Ambient X} (h : v ∈ tangentSpace x) (i : v ≠ 0) (w : E) :
    ∃ r : S, n x r = 0 ∧ differential n x v r = w

@[reducible] def instanceTopology (G : Type)[NormedAddCommGroup G] : TopologicalSpace G := inferInstance
attribute [local instance high] instanceTopology

@[reducible] def instanceAddCommGroup (G : Type)[NormedAddCommGroup G] : AddCommMonoid G := inferInstance
attribute [local instance high] instanceAddCommGroup
@[reducible] def instanceModule (G : Type)[NormedAddCommGroup G][NormedSpace ℝ G] : Module ℝ G := inferInstance
attribute [local instance high] instanceModule

abbrev augmentedAmbient (X : Type)[TopologicalSpace X][SmoothRetract X] := ℝ×Ambient X
abbrev QuadraticCoefficients (X E : Type)[TopologicalSpace X][SmoothRetract X]
 [NormedAddCommGroup E][NormedSpace ℝ E] :=
 augmentedAmbient X→L[ℝ]augmentedAmbient X→L[ℝ]E

def quadraticFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x:X): QuadraticCoefficients X E →L[ℝ] E:=
 (ContinuousLinearMap.apply ℝ E (1, embed x)).comp (ContinuousLinearMap.apply ℝ _ (1, embed x))

lemma exists_affine_separator (x y : X) :
    ∃l:augmentedAmbient X→L[ℝ] ℝ,l (1,embed x)=1 ∧ (x≠y→l (1,embed y)=0):=by
 by_cases e : x = y
 · exact ⟨ContinuousLinearMap.fst ℝ _ _, rfl, fun q => (q e).elim⟩
 obtain ⟨j, k⟩ := dual_pick (sub_ne_zero.mpr (SmoothRetract.isEmbedding.injective.ne e))
 let L := j.comp (ContinuousLinearMap.snd ℝ ℝ (Ambient X) -
                   (ContinuousLinearMap.fst ℝ _ _).smulRight (embed y))
 refine ⟨L,?_, fun _ =>?_⟩
 all_goals simp [L,←map_sub]
 exact k
lemma smoothAt_quadraticFamily
    (x : X) : SmoothAt (quadraticFamily E) x := by
 unfold quadraticFamily; fun_prop

lemma exists_separating_linearForm (x : X) {u : Ambient X} (v : u ≠ 0) :
    ∃l:augmentedAmbient X→L[ℝ]ℝ,l (1,embed x)=0 ∧ l (0,u)=1:=by
 obtain ⟨L, e⟩ := dual_pick v
 exact ⟨L.comp (ContinuousLinearMap.snd ℝ _ _ -
            (ContinuousLinearMap.fst ℝ _ _).smulRight (embed x)),
            by simp, by simp[e]⟩

omit [FiniteDimensional ℝ E] in
lemma exists_direction_at_three_points (x y z : X) (w : E) :
    ∃ r : QuadraticCoefficients X E, quadraticFamily E x r = w ∧ (x ≠ y → quadraticFamily E y r = 0) ∧ (x ≠ z → quadraticFamily E z r = 0) := by
 obtain ⟨l, d, k⟩ := exists_affine_separator x y
 obtain ⟨m, e, h⟩ := exists_affine_separator x z
 refine ⟨l.smulRight (m.smulRight w), ?_, fun o =>?_, fun o =>?_⟩
 · simp [quadraticFamily, d, e]
 · simp [quadraticFamily, k o]
 · simp [quadraticFamily, h o]

lemma quadraticFamily_perturbationFamily : PerturbationFamily (quadraticFamily E (X := X)) := by
 refine ⟨smoothAt_quadraticFamily, exists_direction_at_three_points,?_⟩
 intro x v h p w
 obtain ⟨l, a, b⟩ := exists_separating_linearForm x p
 let r : QuadraticCoefficients X E := l.smulRight ((ContinuousLinearMap.fst ℝ _ _).smulRight w)
 use r
 have d (y : X) : quadraticFamily E y r = l (1, embed y) • w := by simp [quadraticFamily, r]
 refine ⟨by simp[d, a],?_⟩
 have e := differential_apply_clm (p := quadraticFamily E (X := X)) (q := fun _ => r) (smoothAt_quadraticFamily x) (SmoothAt.const x r) v
 rw[show (fun z => quadraticFamily E z r) = (fun z => l (1, embed z) • w) from funext d, differential_apply_const] at e
 simp [differentialProc, b, tangentSpace_eq.1 h] at e
 exact e.symm

/-- Existence of a perturbation family with a finite-dimensional parameter space. -/
lemma exists_perturbationFamily (X : Type)[TopologicalSpace X][SmoothRetract X]
 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (S : Type) (_n : NormedAddCommGroup S) (_r : NormedSpace ℝ S) (_h : FiniteDimensional ℝ S),
      ∃n:X→S→L[ℝ] E,PerturbationFamily n:=⟨QuadraticCoefficients X E,inferInstance,inferInstance,inferInstance,_,quadraticFamily_perturbationFamily⟩
end DifferentialTopology

end

end

end OAI
