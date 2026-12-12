module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Submodule
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Rank and subspace operations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

open Module

variable (K : Type)
section
variable [CommRing K]

lemma asSub_dotPerp : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [Fintype I]
    (S : iSub K I),
    dotPerp (asSub K I S) = asSub K I ✧(dotPerp S) := by
  eventually M =>
  intro _ I _ _ S
  apply Submodule.ext
  simp only [mem_dotPerp]
  lin_transfer
  exact fun _ => mem_dotPerp.symm

lemma asSub_glSub : ∀ᵂ M, ∀ [HasCommRing M K] (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
    (g : iGL K I) (S : iSub K I),
    glSub (asGL K I g) (asSub K I S) = asSub K I ✧(glSub g S) := by
  eventually M =>
  intro _ I _ _ _ g S
  rw [glSub_eq_map]
  lin_transfer
  rfl

lin_rule asSub_dotPerp, asSub_glSub

end
variable [Field K]

-- Existence of a preimage giving the correct rank.
lemma asSub_exists : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (U : Submodule (★ K) (I → ★ K)),
    ∃ S, asSub K I S = U ∧ (finrank (★ K) U : ★ ℕ) = ☆(finrank K S) := by
  eventually M =>
  intro _ I _ _ U
  have := ‡indexWorld
  cases nonempty_fintype I
  let n := finrank (★ K) U
  have hn : finrank (★ K) U = Fintype.card (Fin n) := (Fintype.card_fin _).symm
  obtain ⟨A,ha,e⟩ := exists_minj_range U hn
  obtain ⟨A,rfl⟩ := ‡(asMat_surjective K) I (Fin n) A
  rw [hn, ixOf_card, ← e]
  lin_transfer [ha]
  intro ha
  refine ⟨_,rfl,?_⟩
  rw [LinearMap.finrank_range_of_inj (f := A.mulVecLin) ha, finrank_fintype_fun_eq_card]

lemma asSub_surjective : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I],
    Surjective (asSub K I) := by
  eventually M =>
  intro _ I _ _ U
  obtain ⟨S,h,_⟩ := ‡(asSub_exists K) I U
  exact ⟨S,h⟩

lemma forall_asSub : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (p : Submodule (★ K) (I → ★ K) → Prop),
    (∀ x, p x) ↔ (∀ x, p (asSub K I x)) := by
  eventually M =>
  intro _ I _ _ p
  exact (‡(asSub_surjective K) I).forall

lemma exists_asSub : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (p : Submodule (★ K) (I → ★ K) → Prop),
    (∃ x, p x) ↔ (∃ x, p (asSub K I x)) := by
  eventually M =>
  intro _ I _ _ p
  exact (‡(asSub_surjective K) I).exists

lin_bill forall_asSub
lin_bill exists_asSub
attribute [linStar↓] forall_asSub.linRule exists_asSub.linRule

lemma asSub_finrank : ∀ᵂ M, ∀ [HasField M K] (I : Type) [FrameIx I] [Finite I]
    (S : iSub K I),
    (finrank (★ K) (asSub K I S) : ★ ℕ) = ☆(finrank K S) := by
  eventually M =>
  intro _ I _ _ S
  obtain ⟨T,e,h⟩ := ‡(asSub_exists K) I (asSub K I S)
  obtain rfl := ‡(asSub_injective K) I e
  exact h

lin_rule asSub_finrank

lemma asMat_rank :
    ∀ᵂ M, ∀ [HasField M K] (I J : Type)
      [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
      (A : iMat K I J),
      ((asMat K I J A).rank : ★ ℕ) = ☆(A.rank) := by
  eventually M =>
  intro _ I J _ _ _ _ A
  unfold Matrix.rank
  rw [‡(asMat_range K)]
  lin_transfer
  rfl

lin_rule asMat_rank

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
