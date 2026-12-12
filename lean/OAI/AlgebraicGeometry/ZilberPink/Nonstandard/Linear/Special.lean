module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Blocks
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Canonical matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

open OAI.NumberTheory.Transcendence.MatrixApprox

variable (K : Type)

lemma asMat_basisMap_toIx [Zero K] [One K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I],
    basisMap (★ K) (toIx I) = asMat K (ixOf I).E I ✧1 := by
  eventually M =>
  intro I _
  ext a b
  rw [basisMap_apply]
  split_ifs with h
  · subst a
    lin_transfer
    rw [one_apply_eq]
  · lin_transfer [h]
    exact fun h => (one_apply_ne h).symm

lemma asMat_basisMap_toIx_symm [Zero K] [One K] :
    ∀ᵂ M, ∀ (I : Type) [FrameIx I],
    basisMap (★ K) (toIx I).symm = asMat K I (ixOf I).E ✧1 := by
  eventually M =>
  intro I _
  classical
  ext a b
  rw [basisMap_apply]
  split_ifs with h <;> rw [← (toIx I).apply_eq_iff_eq, Equiv.apply_symm_apply] at h
  · subst b
    lin_transfer
    rw [one_apply_eq]
  · lin_transfer [h]
    exact fun h => (one_apply_ne h).symm

lin_rule asMat_basisMap_toIx, asMat_basisMap_toIx_symm

attribute [local instance] nonempty_matrix

section
variable [Nonempty K]

lemma asMat_replicateCol : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (x : iVec K I),
    replicateCol J (asVec K I x) = asMat K I J ✧(replicateCol _ x) := by
  eventually M =>
  intro I J _ _ x
  ext a b
  change asVec K I x a = _
  lin_transfer
  rfl

lemma asMat_replicateRow : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J]
    (x : iVec K J),
    replicateRow I (asVec K J x) = asMat K I J ✧(replicateRow _ x) := by
  eventually M =>
  intro I J _ _ x
  ext a b
  change asVec K J x b = _
  lin_transfer
  rfl

lemma asMat_vec : ∀ᵂ M, ∀ [IndexWorld M] (I J : Type) [FrameIx I] [FrameIx J]
    (A : iMat K I J),
    (asMat K I J A).vec = asVec K (J × I) ✧A.vec := by
  eventually M =>
  intro _ I J _ _ A
  funext ⟨b,a⟩
  change asMat K I J A a b = _
  lin_transfer [toIx_prod J I b a]
  rintro rfl
  rfl

lin_rule asMat_replicateCol, asMat_replicateRow, asMat_vec

end

lemma asMat_matCoev [Zero K] [One K] :
    ∀ᵂ M, ∀ [IndexWorld M]
      (I : Type) [FrameIx I] [DecidableEq I],
      matCoev I (★ K) = asMat K (I × I) Unit ✧(matCoev _ K) := by
  eventually M =>
  intro _ I _ _
  unfold matCoev
  lin_transfer
  rfl

lin_rule asMat_matCoev

lemma asMat_matEv [Zero K] [One K] :
    ∀ᵂ M, ∀ [IndexWorld M]
      (I : Type) [FrameIx I] [DecidableEq I],
      matEv I (★ K) = asMat K Unit (I × I) ✧(matEv _ K) := by
  eventually M =>
  intro _ I _ _
  unfold matEv
  lin_transfer
  rfl

lin_rule asMat_matEv

lemma asMat_matInl [CommRing K] :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq I],
      matInl I J (★ K) = asMat K (I ⊕ J) I ✧(matInl _ _ K) := by
  eventually M =>
  intro _ _ I J _ _ _
  unfold matInl
  lin_transfer
  rfl

lin_rule asMat_matInl

lemma asMat_matInr [CommRing K] :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq J],
      matInr I J (★ K) = asMat K (I ⊕ J) J ✧(matInr _ _ K) := by
  eventually M =>
  intro _ _ I J _ _ _
  unfold matInr
  lin_transfer
  rfl

lin_rule asMat_matInr

lemma asMat_matFst [CommRing K] :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq I],
      matFst I J (★ K) = asMat K I (I ⊕ J) ✧(matFst _ _ K) := by
  eventually M =>
  intro _ _ I J _ _ _
  unfold matFst
  lin_transfer
  rfl

lin_rule asMat_matFst

lemma asMat_matSnd [CommRing K] :
    ∀ᵂ M, ∀ [IndexWorld M] [HasCommRing M K]
      (I J : Type) [FrameIx I] [FrameIx J] [DecidableEq J],
      matSnd I J (★ K) = asMat K J (I ⊕ J) ✧(matSnd _ _ K) := by
  eventually M =>
  intro _ _ I J _ _ _
  unfold matSnd
  lin_transfer
  rfl

lin_rule asMat_matSnd

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
