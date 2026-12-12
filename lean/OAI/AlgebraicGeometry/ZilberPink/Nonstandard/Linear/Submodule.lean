module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Matrix

/-!
# Internal and external submodules
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

variable (K : Type)

section
variable [Semiring K]

lemma asSub_mem : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I]
    (S : iSub K I) (x : iVec K I),
    asVec K I x ∈ asSub K I S ↔ ☆(x ∈ S) := by
  eventually M =>
  intro _ I _ S x
  refine ⟨?_, fun h => Submodule.subset_span ⟨_,h,rfl⟩⟩
  have key : ∀ v ∈ asSub K I S, ∃ y : iVec K I, ☆(y ∈ S) ∧ asVec K I y = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ h => exact h
    | zero =>
      lin_transfer
      exact ⟨0, S.zero_mem, rfl⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨y,hy,rfl⟩ := ih₁
      obtain ⟨z,hz,rfl⟩ := ih₂
      lin_transfer [hy,hz]
      exact fun hy hz => ⟨_, S.add_mem hy hz, rfl⟩
    | smul _ _ _ ih =>
      obtain ⟨y,hy,rfl⟩ := ih
      lin_transfer [hy]
      exact fun hy => ⟨_, S.smul_mem _ hy, rfl⟩
  intro h
  obtain ⟨y,hy,e⟩ := key _ h
  lin_transfer [hy,e]
  rintro h rfl
  exact h

lin_rule asSub_mem

lemma asSub_le : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (S T : iSub K I),
    asSub K I S ≤ asSub K I T ↔ ☆(S ≤ T) := by
  eventually M =>
  intro _ I _ _ S T
  show (∀ x, _ → _) ↔ _
  lin_transfer
  rfl

lin_rule asSub_le

lemma asSub_eq : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (S T : iSub K I),
    asSub K I S = asSub K I T ↔ S = T := by
  eventually M =>
  intro _ I _ _ S T
  rw [le_antisymm_iff]
  lin_transfer
  rw [← le_antisymm_iff]

lin_rule asSub_eq

lemma asSub_lt : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (S T : iSub K I),
    asSub K I S < asSub K I T ↔ ☆(S < T) := by
  eventually M =>
  intro _ I _ _ S T
  rw [lt_iff_le_not_ge]
  lin_transfer
  rw [← lt_iff_le_not_ge]

lin_rule asSub_lt

lemma asSub_injective : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I],
    Injective (asSub K I) := by
  eventually M =>
  intro _ I _ _ S T
  exact (‡(asSub_eq K) I S T).mp

lemma asSub_bot : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I],
    (⊥ : Submodule (★ K) (I → ★ K)) = asSub K I ✧⊥ := by
  eventually M =>
  intro _ I _ _
  apply Submodule.ext
  simp only [Submodule.mem_bot]
  lin_transfer
  simp [Submodule.mem_bot]

lin_rule asSub_bot

lemma asSub_top : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I],
    (⊤ : Submodule (★ K) (I → ★ K)) = asSub K I ✧⊤ := by
  eventually M =>
  intro _ I _ _
  apply Submodule.ext
  simp only [Submodule.mem_top]
  lin_transfer
  simp [Submodule.mem_top]

lin_rule asSub_top

lemma asSub_inf : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (S T : iSub K I),
    asSub K I S ⊓ asSub K I T = asSub K I ✧(S ⊓ T) := by
  eventually M =>
  intro _ I _ _ S T
  apply Submodule.ext
  simp only [Submodule.mem_inf]
  lin_transfer
  simp [Submodule.mem_inf]

lin_rule asSub_inf

lemma asSub_sup : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (S T : iSub K I),
    asSub K I S ⊔ asSub K I T = asSub K I ✧(S ⊔ T) := by
  eventually M =>
  intro _ I _ _ S T
  apply Submodule.ext
  simp only [Submodule.mem_sup]
  lin_transfer
  simp [Submodule.mem_sup]

lin_rule asSub_sup

lemma asSub_span_singleton : ∀ᵂ M, ∀ [HasSemiring M K] (I : Type) [FrameIx I] [Finite I]
    (x : iVec K I),
    (★ K) ∙ asVec K I x = asSub K I ✧(K ∙ x) := by
  eventually M =>
  intro _ I _ _ x
  apply Submodule.ext
  simp only [Submodule.mem_span_singleton]
  lin_transfer
  simp [Submodule.mem_span_singleton]

lin_rule asSub_span_singleton

end

variable [CommSemiring K]

section
variable [M : World] [HasCommSemiring M K]
  (I J : Type) [FrameIx I] [FrameIx J] [Fintype J]

@[linStar]
lemma asMat_toLin' [DecidableEq J] (A : iMat K I J) :
    (asMat K I J A).toLin' = (asMat K I J A).mulVecLin :=
  toLin'_apply' _

@[linStar]
lemma asMat_mulVecLin_fun (A : iMat K I J) :
    ((asMat K I J A).mulVecLin : (J → ★ K) → I → ★ K) = (asMat K I J A).mulVec :=
  rfl
end

lemma asMat_mulVec_injective : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J),
    Injective (asMat K I J A).mulVec ↔ ☆(Injective A.mulVec) := by
  eventually M =>
  intro _ I J _ _ _ _ A
  unfold Injective
  lin_transfer
  rfl

lin_rule asMat_mulVec_injective

lemma asMat_mulVec_surjective : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J),
    Surjective (asMat K I J A).mulVec ↔ ☆(Surjective A.mulVec) := by
  eventually M =>
  intro _ I J _ _ _ _ A
  unfold Surjective
  lin_transfer
  rfl

lin_rule asMat_mulVec_surjective

lemma asSub_map : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (S : iSub K J),
    (asSub K J S).map (asMat K I J A).mulVecLin =
      asSub K I ✧(S.map A.mulVecLin) := by
  eventually M =>
  intro _ I J _ _ _ _ A S
  apply Submodule.ext
  simp only [Submodule.mem_map]
  lin_transfer
  intro x
  symm
  exact Submodule.mem_map

lin_rule asSub_map

lemma asSub_comap : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J) (S : iSub K I),
    (asSub K I S).comap (asMat K I J A).mulVecLin =
      asSub K J ✧(S.comap A.mulVecLin) := by
  eventually M =>
  intro _ I J _ _ _ _ A S
  apply Submodule.ext
  simp only [Submodule.mem_comap]
  lin_transfer
  intro x
  symm
  exact Submodule.mem_comap

lin_rule asSub_comap

lemma asMat_range : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J),
    LinearMap.range (asMat K I J A).mulVecLin =
      asSub K I ✧(LinearMap.range A.mulVecLin) := by
  eventually M =>
  intro _ I J _ _ _ _ A
  apply Submodule.ext
  simp only [LinearMap.mem_range]
  lin_transfer
  intro x
  symm
  exact LinearMap.mem_range

lin_rule asMat_range

lemma asMat_ker : ∀ᵂ M, ∀ [HasCommSemiring M K]
    (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat K I J),
    LinearMap.ker (asMat K I J A).mulVecLin =
      asSub K J ✧(LinearMap.ker A.mulVecLin) := by
  eventually M =>
  intro _ I J _ _ _ _ A
  apply Submodule.ext
  simp only [LinearMap.mem_ker]
  lin_transfer
  intro x
  symm
  exact LinearMap.mem_ker

lin_rule asMat_ker

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
