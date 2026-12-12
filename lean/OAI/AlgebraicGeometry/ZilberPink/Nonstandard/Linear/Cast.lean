module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-!
# SectorChoice internal matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

variable (K L : Type)

section
variable [CommSemiring K] [Semiring L] [Algebra K L]
attribute [local instance] starAlgebra

lemma asMat_algebraMap :
    ∀ᵂ M, ∀ [HasCommSemiring M K] [HasSemiring M L] [HasAlgebra M K L]
      (I J : Type) [FrameIx I] [FrameIx J] (X : iMat K I J),
      (asMat K I J X).map (algebraMap (★ K) (★ L)) =
        asMat L I J ✧(X.map (algebraMap K L)) := by
  eventually M =>
  intro _ _ _ I J _ _ X
  ext a b
  change liftMap (algebraMap K L) (asMat K I J X a b) = _
  lin_transfer
  rfl

lin_rule asMat_algebraMap

lemma asVec_algebraMap :
    ∀ᵂ M, ∀ [HasCommSemiring M K] [HasSemiring M L] [HasAlgebra M K L]
      (I : Type) [FrameIx I] (x : iVec K I),
      (algebraMap (★ K) (★ L)) ∘ asVec K I x =
        asVec L I ✧(algebraMap K L ∘ x) := by
  eventually M =>
  intro _ _ _ I _ x
  ext a
  change liftMap (algebraMap K L) (asVec K I x a) = _
  lin_transfer
  rfl

lemma asMat_algebraMap_mapMatrix :
    ∀ᵂ M, ∀ [HasCommSemiring M K] [HasSemiring M L] [HasAlgebra M K L]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (X : iMat K I I),
      (algebraMap (★ K) (★ L)).mapMatrix (asMat K I I X) =
        asMat L I I ✧((algebraMap K L).mapMatrix X) := by
  eventually M =>
  intro _ _ _ I _ _ _ X
  change (asMat K I I X).map (algebraMap (★ K) (★ L)) = _
  lin_transfer
  rfl

lin_rule asVec_algebraMap, asMat_algebraMap_mapMatrix

end

section
variable [CommRing K] [CommRing L] [Algebra K L]
attribute [local instance] starAlgebra

lemma asGL_algebraMap :
    ∀ᵂ M, ∀ [HasCommRing M K] [HasCommRing M L] [HasAlgebra M K L]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I] (g : iGL K I),
      GeneralLinearGroup.map (algebraMap (★ K) (★ L)) (asGL K I g) =
        asGL L I ✧(GeneralLinearGroup.map (algebraMap K L) g) := by
  eventually M =>
  intro _ _ _ I _ _ _ g
  apply Units.ext
  change (asGL K I g).val.map (algebraMap (★ K) (★ L)) = _
  lin_transfer
  rfl

lin_rule asGL_algebraMap

end

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
