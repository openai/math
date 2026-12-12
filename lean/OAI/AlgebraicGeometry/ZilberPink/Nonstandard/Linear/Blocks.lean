module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-!
# Sums and products of framed indices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

variable (K : Type)

open scoped Kronecker

lemma asVec_sumElim [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K I) (y : iVec K J),
      Sum.elim (asVec K I x) (asVec K J y) =
        asVec K (I ⊕ J) ✧(Sum.elim x y) := by
  eventually M =>
  intro _ I J _ _ x y
  ext (a|b)
  · rw [Sum.elim_inl]
    lin_transfer [toIx_inl I J a]
    rintro rfl; rfl
  · rw [Sum.elim_inr]
    lin_transfer [toIx_inr I J b]
    rintro rfl; rfl

lemma asVec_inl [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K (I ⊕ J)),
      asVec K (I ⊕ J) x ∘ Sum.inl =
        asVec K I ✧(x ∘ Sum.inl) := by
  eventually M =>
  intro _ I J _ _ x
  ext a
  rw [Function.comp_apply]
  lin_transfer [toIx_inl I J a]
  rintro rfl; rfl

lemma asVec_inr [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K (I ⊕ J)),
      asVec K (I ⊕ J) x ∘ Sum.inr =
        asVec K J ✧(x ∘ Sum.inr) := by
  eventually M =>
  intro _ I J _ _ x
  ext b
  rw [Function.comp_apply]
  lin_transfer [toIx_inr I J b]
  rintro rfl; rfl

lin_rule asVec_sumElim, asVec_inl, asVec_inr

attribute [local instance] nonempty_matrix

lemma asMat_fromRows [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J L : Type) [FrameIx I] [FrameIx J] [FrameIx L]
      (X : iMat K I L) (Y : iMat K J L),
      fromRows (asMat K I L X) (asMat K J L Y) =
        asMat K (I ⊕ J) L ✧(fromRows X Y) := by
  eventually M =>
  intro _ I J L _ _ _ X Y
  ext (a|b) c
  · change asMat K I L X a c = _
    lin_transfer [toIx_inl I J a]
    rintro rfl; rfl
  · change asMat K J L Y b c = _
    lin_transfer [toIx_inr I J b]
    rintro rfl; rfl

lemma asMat_fromCols [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J L : Type) [FrameIx I] [FrameIx J] [FrameIx L]
      (X : iMat K L I) (Y : iMat K L J),
      fromCols (asMat K L I X) (asMat K L J Y) =
        asMat K L (I ⊕ J) ✧(fromCols X Y) := by
  eventually M =>
  intro _ I J L _ _ _ X Y
  ext c (a|b)
  · change asMat K L I X c a = _
    lin_transfer [toIx_inl I J a]
    rintro rfl; rfl
  · change asMat K L J Y c b = _
    lin_transfer [toIx_inr I J b]
    rintro rfl; rfl

lin_rule asMat_fromRows, asMat_fromCols

lemma asMat_fromBlocks [Nonempty K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J L H : Type)
      [FrameIx I] [FrameIx J] [FrameIx L] [FrameIx H]
      (A : iMat K I L) (B : iMat K I H)
      (C : iMat K J L) (D : iMat K J H),
      fromBlocks (asMat K I L A) (asMat K I H B) (asMat K J L C) (asMat K J H D) =
        asMat K (I ⊕ J) (L ⊕ H) ✧(fromBlocks A B C D) := by
  eventually M =>
  intro _ I J L H _ _ _ _ A B C D
  rw [← fromRows_fromCols_eq_fromBlocks]
  lin_transfer
  rw [fromRows_fromCols_eq_fromBlocks]

lemma asMat_kronecker [Nonempty K] [Mul K] :
    ∀ᵂ M, ∀ [IndexWorld M] (I J L H : Type)
      [FrameIx I] [FrameIx J] [FrameIx L] [FrameIx H]
      (X : iMat K I L) (Y : iMat K J H),
      asMat K I L X ⊗ₖ asMat K J H Y =
        asMat K (I × J) (L × H) ✧(X ⊗ₖ Y) := by
  eventually M =>
  intro _ I J L H _ _ _ _ X Y
  ext ⟨a,b⟩ ⟨c,d⟩
  change asMat K I L X a c * asMat K J H Y b d = _
  lin_transfer [toIx_prod I J a b, toIx_prod L H c d]
  rintro rfl rfl
  rfl

lin_rule asMat_fromBlocks, asMat_kronecker

variable [CommRing K]

lemma asVec_vecTensor :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K I) (y : iVec K J),
      vecTensor (asVec K I x) (asVec K J y) =
        asVec K (I × J) ✧(vecTensor x y) := by
  eventually M =>
  intro _ _ I J _ _ x y
  ext ⟨a,b⟩
  change asVec K I x a * asVec K J y b = _
  lin_transfer [toIx_prod I J a b]
  rintro rfl
  rfl

lemma asVec_vecSumEquiv :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K I) (y : iVec K J),
      vecSumEquiv I J (★ K) (asVec K I x, asVec K J y) =
        asVec K (I ⊕ J) ✧(vecSumEquiv _ _ K (x,y)) := by
  eventually M =>
  intro _ _ I J _ _ x y
  change Sum.elim (asVec K I x) (asVec K J y) = _
  lin_transfer
  rfl

lemma asVec_vecSumEquiv_symm :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J]
      (x : iVec K (I ⊕ J)),
      (vecSumEquiv I J (★ K)).symm (asVec K (I ⊕ J) x) =
        (asVec K I ✧(((vecSumEquiv _ _ K).symm x).1),
         asVec K J ✧(((vecSumEquiv _ _ K).symm x).2)) := by
  eventually M =>
  intro _ _ I J _ _ x
  change (asVec K (I ⊕ J) x ∘ Sum.inl, asVec K (I ⊕ J) x ∘ Sum.inr) = _
  rw [Prod.mk.injEq]
  lin_transfer
  exact ⟨rfl,rfl⟩

lin_rule asVec_vecTensor, asVec_vecSumEquiv, asVec_vecSumEquiv_symm

lemma asGL_glSum :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J]
      [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
      (g : iGL K I) (h : iGL K J),
      glSum (asGL K I g, asGL K J h) =
        asGL K (I ⊕ J) ✧(glSum (g,h)) := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ g h
  apply Units.ext
  rw [glSum_val]
  lin_transfer
  rfl

lemma asGL_glTens :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J]
      [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
      (g : iGL K I) (h : iGL K J),
      glTens (asGL K I g, asGL K J h) =
        asGL K (I × J) ✧(glTens (g,h)) := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ g h
  apply Units.ext
  rw [glTens_val]
  lin_transfer
  rfl

lemma asGL_glDual :
    ∀ᵂ M, ∀ [HasCommRing M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g : iGL K I),
      glDual (asGL K I g) = asGL K I ✧(glDual g) := by
  eventually M =>
  intro _ I _ _ _ g
  apply Units.ext
  rw [glDual_val]
  lin_transfer
  rfl

lin_rule asGL_glSum, asGL_glTens, asGL_glDual

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
