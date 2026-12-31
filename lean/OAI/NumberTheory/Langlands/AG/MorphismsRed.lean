module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.Fiber
import OAI.NumberTheory.Langlands.AG.Reduced

/-! # Reduced closed subschemes -/

public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k}

lemma ClosedImm.redIso {i : Y ⟶ X} (hi : ClosedImm i) (hr : Reduced Y)
    (S : Set X.Pt) (e : Set.range (ptMap i) = S) :
    ∃ u : (X.red S).space ⟶ Y, u ≫ i = (X.red S).ι ∧ IsIso u := by
  obtain ⟨v, hv⟩ := hr.exists_red_lift i e.le
  obtain ⟨u, hu⟩ := hi.exists_lift (reduced_red S) (X.red S).ι
    (by rw [e, range_red])
  have := hi.mono
  exact ⟨u, hu, v,
    (cancel_mono (X.red S).ι).mp (by rw [Category.assoc, hv, hu, Category.id_comp]),
    (cancel_mono i).mp (by rw [Category.assoc, hu, hv, Category.id_comp])⟩

lemma OpenImm.preimage_red {f : X ⟶ Y} (hf : OpenImm f) (T : Set Y.Pt) :
    (Y.red T).preimage f = X.red (ptMap f ⁻¹' T) :=
  Subsp.ext fun _ x => (hf.red_iff x T).symm

private lemma closedImm_red_spec {A : CommAlgCat.{0} k} {S : Set (Spec A).Pt} (hS : IsClosed S) :
    ClosedImm ((Spec A).red S).ι := by
  obtain ⟨B, φ, hB, _, e, hφ⟩ := affine_reduced_locus _
    (hS.preimage (ptSpec A).symm.continuous)
  have he : Set.range (ptMap (Spec.map φ)) = S := by
    apply (ptSpec A).symm.surjective.preimage_injective
    rw [← e]
    ext p
    rw [Set.mem_preimage]
    constructor
    · rintro ⟨x, h⟩
      exact ⟨ptSpec B x, by rw [← ptSpec_ptMap, h]; simp⟩
    · rintro ⟨q, rfl⟩
      refine ⟨(ptSpec B).symm q, (ptSpec A).injective ?_⟩
      rw [ptSpec_ptMap]
      simp
  have hi := (closedImm_spec φ).mpr hφ
  obtain ⟨u, hu, his⟩ := hi.redIso (reduced_spec B) S he
  rw [← hu]
  exact (BaseStable.of_iso ClosedImm u).comp hi

lemma closedImm_red [IsScheme X] {S : Set X.Pt} (hS : IsClosed S) :
    ClosedImm (X.red S).ι := by
  refine TargetLocal.of_chart ClosedImm (relZariski _) (fun A x hx => ?_)
  refine BaseStable.factor ClosedImm ((X.red S).isPullback_preimage (ofPoint x)).flip ?_
    (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)
  rw [hx.preimage_red]
  exact closedImm_red_spec (hS.preimage (continuous_ptMap _))

end OAI.NumberTheory.Langlands.AG
