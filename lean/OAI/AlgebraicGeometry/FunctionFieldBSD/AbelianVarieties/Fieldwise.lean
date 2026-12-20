module

public import OAI.NumberTheory.Transcendence.Modularity.EC.FiberwiseFlat

/-!
# Flatness and surjectivity criteria on fibres
-/

public section
open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.Fiberwise.Fieldwise

variable {X Y S : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ S}

lemma surjective (h : Fieldwise (@Surjective) f g) : Surjective f := by
  constructor
  intro y
  have hy := h (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
    (k := Y.residueField y) (𝟙 _) _ (Category.id_comp _).symm
  obtain ⟨x,-⟩ := hy.1 (Classical.arbitrary _)
  refine ⟨pullback.fst f (Y.fromSpecResidueField y) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition,
    Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

private lemma flat_aux [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : Fieldwise (@Flat) f g) {R : Type} [CommRing R] (i : Sp R ⟶ S) :
    Flat (pullback.snd f (pullback.fst g i)) := by
  have pb := IsPullback.of_hasPullback f (pullback.fst g i)
  have : Flat (pullback.snd f (pullback.fst g i) ≫ pullback.snd g i) :=
    MorphismProperty.of_isPullback (pb.paste_vert (.of_hasPullback g i)) inferInstance
  apply flat _ (pullback.snd g i)
  intro _ _ _ _ _ sq _ _ a b e
  exact h.base pb sq a (b ≫ i) (by rw [pullback.condition, ← Category.assoc, e, Category.assoc])

lemma flat [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : Fieldwise (@Flat) f g) : Flat f := by
  have : IsZariskiLocalAtTarget @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Flat.{0}) (Q := RingHom.Flat)
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) (S.affineCover.pullback₁ g)]
  exact fun i => h.flat_aux (S.affineCover.f i)

end OAI.NumberTheory.Transcendence.Modularity.Fiberwise.Fieldwise
