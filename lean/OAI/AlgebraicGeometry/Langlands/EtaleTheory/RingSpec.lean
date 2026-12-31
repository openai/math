module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Absolute spectrum as a space -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

namespace spec

variable {X : Space ℤ}
variable {R S : Type} [CommRing R] [CommRing S]

theorem spec_eq (A : CommAlgCat.{0} ℤ) : Spec A = spec A := by
  have : A = @CommAlgCat.of ℤ _ A _ (Ring.toIntAlgebra A) := by
    rw [Subsingleton.elim (Ring.toIntAlgebra A) (inferInstance : Algebra ℤ A)]
    rfl
  exact congrArg Spec this

lemma aff (h : IsAffine X) : ∃ (A : Type) (_ : CommRing A), Nonempty (spec A ≅ X) := by
  obtain ⟨A, e⟩ := h
  exact ⟨A, _, spec_eq A ▸ e⟩

lemma sp_injective : Function.Injective (sp (R := R) (S := S)) := by
  intro f g h
  exact congrArg (fun i => (i.app (𝟙 _)).hom.toRingHom) h

lemma sp_surjective : Function.Surjective (sp (R := R) (S := S)) := by
  intro f
  exact ⟨(f.app (𝟙 _)).hom.toRingHom, ofPoint_app_id f⟩

lemma chart [IsScheme X] (x : X.Pt) :
    ∃ (R : Type) (_ : CommRing R) (i : spec R ⟶ X),
      OpenImm i ∧ x ∈ Set.range (ptMap i) := by
  obtain ⟨c, h⟩ := Chart.cover x
  refine ⟨c.A, inferInstance, ?_⟩
  rw [← spec_eq]
  exact ⟨_, c.openImm, by rwa [c.range_ptMap]⟩

lemma chart_at [IsScheme X] {K : Type} [Field K] (x : spec K ⟶ X) :
    ∃ (A : Type) (_ : CommRing A) (i : spec A ⟶ X) (p : A →+* K),
      OpenImm i ∧ sp p ≫ i = x := by
  let E := ptSpec (.of ℤ K)
  obtain ⟨A, _, i, hi, hx⟩ := chart (ptMap x (E.symm ⊥))
  obtain ⟨y, hy⟩ := hi.exists_lift x (by
    rintro _ ⟨t, rfl⟩
    rwa [E.injective.subsingleton.elim t (E.symm ⊥)])
  obtain ⟨p, rfl⟩ := sp_surjective y
  exact ⟨_, _, _, _, hi, hy⟩

end spec
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
