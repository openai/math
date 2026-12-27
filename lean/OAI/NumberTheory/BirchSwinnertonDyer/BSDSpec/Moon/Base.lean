module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.SpreadModel
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Base models for the pole theorem

Fields finite, or number fields; nonempty opens of the canonical model.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory NumberField

variable {K : Type} [Field K] {B B' : Scheme.{0}}
  {η : Spec (.of K) ⟶ B} {η' : Spec (.of K) ⟶ B'}

/-- For a number field, the canonical integral model. -/
noncomputable abbrev integersPt (K : Type) [Field K] :
    Spec (.of K) ⟶ Spec (.of (𝓞 K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))

def Base (η : Spec (.of K) ⟶ B) : Prop :=
  IsIso η ∧ Finite K ∨
    ∃ (_ : NumberField K) (j : B ⟶ Spec (.of (𝓞 K))),
      IsOpenImmersion j ∧ η ≫ j = integersPt K

lemma Base.model (h : Base η) : Model η := by
  rcases h with ⟨_, _⟩ | ⟨_, j, _, hj⟩
  · have : Model (𝟙 (Spec (.of K))) := by
      rw [← Spec.map_id]
      exact Model.spec K K
    exact this.of_open (inv η) (by simp)
  · exact (Model.spec (𝓞 K) K).of_open j hj

lemma Base.finite (K : Type) [Field K] [Finite K] : Base (𝟙 (Spec (.of K))) :=
  .inl ⟨inferInstance, inferInstance⟩

lemma Base.integers (K : Type) [Field K] [NumberField K] : Base (integersPt K) :=
  .inr ⟨inferInstance, 𝟙 _, inferInstance, by simp⟩

lemma Base.of_open (h : Base η) (i : B' ⟶ B) [IsOpenImmersion i]
    (comm : η' ≫ i = η) : Base η' := by
  rcases h with ⟨_, _⟩ | ⟨_, j, _, hj⟩
  · refine .inl ⟨?_, inferInstance⟩
    exact ⟨i ≫ inv η, by rw [← Category.assoc, comm, IsIso.hom_inv_id],
      (cancel_mono i).mp (by simp [Category.assoc, comm])⟩
  · exact .inr ⟨inferInstance, i ≫ j, inferInstance, by rw [← Category.assoc, comm, hj]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
