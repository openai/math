module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.CartierCoord
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.Covector

variable {S : Scheme.{0}}
local notation "R" => Reg S

lemma finitePB {X : Scheme} (f : X ⟶ S)
    (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
    (q : X ⟶ Sp A) (pb : IsPullback q f (Sp.map (algebraMap R A)) S.toSpecΓ) :
    IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f ∧
      ∀ x : S, f.finrank x = Module.rankAtStalk A (S.toSpecΓ x : PrimeSpectrum R) := by
  have : IsFinite (Sp.map (algebraMap R A)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat (Sp.map (algebraMap R A)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have := Module.finitePresentation_of_projective R A
  have : LocallyOfFinitePresentation (Sp.map (algebraMap R A)) :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  refine ⟨MorphismProperty.of_isPullback pb inferInstance,
    MorphismProperty.of_isPullback pb inferInstance,
    MorphismProperty.of_isPullback pb inferInstance, fun x => ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ pb]
  exact Scheme.Hom.finrank_SpecMap_algebraMap ..

lemma coord_rank {X : Scheme} [IsAffine S] [IsAffine X] (π : X ⟶ S)
    [Module.Finite R (Coord π)] [Module.Projective R (Coord π)] (x : S) :
    π.finrank x = Module.rankAtStalk (Coord π) (S.toSpecΓ x : PrimeSpectrum R) := by
  have p : IsPullback X.toSpecΓ π (Spec.map π.appTop) S.toSpecΓ :=
    .of_horiz_isIso ⟨(Scheme.toSpecΓ_naturality _).symm⟩
  have h := finitePB π (Coord π)
  exact (h X.toSpecΓ p).2.2.2 x

instance {X : Scheme} [IsAffine S] (π : X ⟶ S) [IsFinite π] :
    Module.Finite R (Coord π) := by
  have := isAffine_of_isAffineHom π
  exact π.finite_appTop

instance {X : Scheme} [IsAffine S] (π : X ⟶ S) [IsFinite π] [Flat π]
    [LocallyOfFinitePresentation π] :
    Module.Projective R (Coord π) := by
  have := isAffine_of_isAffineHom π
  have : Module.Flat R (Coord π) := π.flat_appTop
  have : Algebra.FinitePresentation R (Coord π) := π.finitePresentation_appTop
  have : Module.FinitePresentation R (Coord π) := by
    apply Module.FinitePresentation.of_finite_of_finitePresentation
  exact Module.Flat.projective_of_finitePresentation

end OAI.NumberTheory.Transcendence.AGp.Covector
