module

public import OAI.DifferentialTopology.Handles.FramedPairs
public import OAI.DifferentialTopology.OrientedSphereCharts
public import OAI.DifferentialTopology.MatchGerms
public import OAI.DifferentialTopology.MatchingFrames

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev asContinuousLinearMap (e : E ≃ₗᵢ[ℝ] E) := (e.toContinuousLinearEquiv : E →L[ℝ] E)

lemma orthogonal_parity (M : E →L[ℝ] E) :
    ∃ e : E ≃ₗᵢ[ℝ] E, detSign (asContinuousLinearMap e) = detSign M := by
  by_cases h : Nontrivial E
  · rcases Int.units_eq_one_or (detSign M) with p|p
    · rw [p]; exact ⟨.refl ℝ E, detSign_one E⟩
    · have := h
      obtain ⟨e, d⟩ := flip_det (E := E)
      rw [p]; exact ⟨e, detSign_minus d⟩
  · have := not_nontrivial_iff_subsingleton.mp h
    refine ⟨.refl ℝ E, congr_arg detSign ?_⟩
    ext
    exact Subsingleton.elim _ _

variable {X Y : Type} [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma abelianHolonomy {x : X} {f : X → Y} {j l : X × E → Y} {P U : Set Y}
    (g : RelativeChartCondition f x P) (u : U ∈ 𝓝 (f x))
    (a : ThickeningAt j f x) (b : ThickeningAt l f x) :
    ∃ t : E ≃ₗᵢ[ℝ] E, AmbientIsotopicOn (j ∘ Prod.map id t) l {(x,0)} U P := by
  obtain ⟨t, d⟩ := orthogonal_parity (frameTransition l j x)
  let v := fun _ : X => asContinuousLinearMap t
  have e : (asContinuousLinearMap t).IsInvertible := make_iso t.bijective
  have c := a.tilt (M := v) (.const _ _) e
  have r := c.frameTransition_comp a l
  rw [a.frameTransition_changeNormalFrame] at r
  have q : detSign (frameTransition l (changeNormalFrame j v) x) = 1 := by
    have w := congr_arg detSign r
    rw [detSign_comp e (b.invert c), d,← mul_one (detSign (frameTransition l j x))] at w
    simpa using w
  refine ⟨t,?_⟩
  rw [← singleton_prod_singleton]
  apply relative_isotopy_of_frames isCompact_singleton (f := f)
    (by rintro _ rfl; exact c) (by rintro _ rfl; exact b) (by simp)
    (by simpa using u) (by rintro _ rfl; exact g)
  exact (HomotopicOn.single (b.invert c) q).congrNear (fun _ _ => rfl) (by simp; rfl)

variable {I : Type} {U : I → Set Y} {P : Set Y}

section
omit [SmoothRetract X]
lemma ambientIsotopy_apart {p : I → Y ≃ₜ Y}
    (w : Pairwise (Disjoint on U))
    (a : ∀ i, IsAmbientIsotopyEnd (p i) (U i))
    (b : ∀ i, EqOn (p i) id P)
    (s : Finset I) :
    ∃ q : Y ≃ₜ Y, IsAmbientIsotopyEnd q univ ∧ EqOn ⇑q id P ∧
      (∀ i ∈ s, EqOn q (p i) (U i)) ∧ ∀ i ∉ s, EqOn q id (U i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨.refl _, IsAmbientIsotopyEnd.refl _, fun _ _ => rfl, by simp, fun _ _ _ _ => rfl⟩
  | insert i s h ih =>
    obtain ⟨q, v, d, e, f⟩ := ih
    refine ⟨(p i).trans q, ((a i).weaken (subset_univ _)).trans v,
      fun x t => (by rw [Homeomorph.trans_apply, b i t, id_eq, d t]; rfl),?_,?_⟩
    · intro j k x m
      rcases Finset.mem_insert.mp k with rfl|g
      · exact f j h ((a j).mapsTo_support m)
      change q (p i x) = _
      have r := (w (show j ≠ i by rintro rfl; exact h g)).notMem_of_mem_left m
      rw [(a i).fixed_outside _ r]; exact e j g m
    · intro j k x m
      simp only [Finset.mem_insert, not_or] at k
      rw [Homeomorph.trans_apply, (a i).fixed_outside _ ((w k.1).notMem_of_mem_left m)]
      exact f j k.2 m
end

end DifferentialTopology.Handles

end

end

end OAI
