module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Determinant

/-!
# Internal and external general linear group elements
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open OAI.NumberTheory.Transcendence.Groups Matrix Function

variable (K : Type)

section
variable [Semiring K]

lemma asMat_isUnit :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (X : iMat K I I), IsUnit (asMat K I I X) ↔ ☆(IsUnit X) := by
  eventually M =>
  intro _ I _ _ _ X
  rw [isUnit_iff_exists]
  lin_transfer
  exact isUnit_iff_exists.symm

lin_rule asMat_isUnit

lemma asGL_val :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g : iGL K I), (asGL K I g).val = asMat K I I ✧g.val := by
  eventually M =>
  intro _ I _ _ _ g
  have h : IsUnit (asMat K I I ✧g.val) := by
    lin_transfer
    exact g.isUnit
  rw [asGL, dite_eq_left h]
  exact h.unit_spec

lin_rule asGL_val

lemma asGL_eq :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g h : iGL K I), asGL K I g = asGL K I h ↔ g = h := by
  eventually M =>
  intro _ I _ _ _ g h
  rw [Units.ext_iff]
  lin_transfer
  exact Units.ext_iff.symm

lin_rule asGL_eq

lemma asGL_injective :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I],
      Injective (asGL K I) := by
  eventually M =>
  intro _ I _ _ _ g h
  exact (‡(asGL_eq K) I g h).mp

lemma asGL_surjective :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I],
      Surjective (asGL K I) := by
  eventually M =>
  intro _ I _ _ _
  suffices ∀ X, IsUnit X → ∃ g, (asGL K I g).val = X by
    intro h
    obtain ⟨g,hg⟩ := this _ h.isUnit
    exact ⟨g, Units.ext hg⟩
  lin_transfer
  exact fun _ u => u

lemma forall_asGL :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (p : GL I (★ K) → Prop),
      (∀ g, p g) ↔ (∀ g, p (asGL K I g)) := by
  eventually M =>
  intro _ I _ _ _ p
  exact (‡(asGL_surjective K) I).forall

lemma exists_asGL :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (p : GL I (★ K) → Prop),
      (∃ g, p g) ↔ (∃ g, p (asGL K I g)) := by
  eventually M =>
  intro _ I _ _ _ p
  exact (‡(asGL_surjective K) I).exists

lin_bill forall_asGL
lin_bill exists_asGL
attribute [linStar↓] forall_asGL.linRule exists_asGL.linRule

lemma asGL_one :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I],
      (1 : GL I (★ K)) = asGL K I ✧1 := by
  eventually M =>
  intro _ I _ _ _
  apply Units.ext
  rw [Units.val_one]
  lin_transfer
  rfl

lemma asGL_mul :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g h : iGL K I), asGL K I g * asGL K I h = asGL K I ✧(g * h) := by
  eventually M =>
  intro _ I _ _ _ g h
  apply Units.ext
  rw [Units.val_mul]
  lin_transfer
  rfl

lin_rule asGL_one, asGL_mul

lemma asGL_inv :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g : iGL K I), (asGL K I g)⁻¹ = asGL K I ✧(g⁻¹) := by
  eventually M =>
  intro _ I _ _ _ g
  rw [inv_eq_iff_mul_eq_one]
  lin_transfer
  simp

lemma asGL_pow :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g : iGL K I) (n : ℕ),
      asGL K I g ^ n = asGL K I ✧(g ^ ⬡(n : ★ ℕ)) := by
  eventually M =>
  intro _ I _ _ _ g n
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  lin_transfer
  rw [Units.val_pow_eq_pow_val]

lin_rule asGL_inv, asGL_pow

lemma asGL_smul :
    ∀ᵂ M, ∀ [HasSemiring M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      (g : iGL K I) (x : iVec K I),
      asGL K I g • asVec K I x = asVec K I ✧(g • x) := by
  eventually M =>
  intro _ I _ _ _ g x
  change (asGL K I g).val *ᵥ asVec K I x = _
  lin_transfer
  rfl

lin_rule asGL_smul

end

variable [CommRing K]

lemma asGL_toIx :
    ∀ᵂ M, ∀ [HasCommRing M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      [DecidableEq (ixOf I).E] [Fintype (ixOf I).E]
      (g : iGL K I),
      glReindex (toIx I) (asGL K I g) = asGL K (ixOf I).E g := by
  eventually M =>
  intro _ I _ _ _ _ _ g
  apply Units.ext
  rw [glReindex_val]
  lin_transfer
  rfl

lemma asGL_toIx_symm :
    ∀ᵂ M, ∀ [HasCommRing M K]
      (I : Type) [FrameIx I] [DecidableEq I] [Fintype I]
      [DecidableEq (ixOf I).E] [Fintype (ixOf I).E]
      (g : iGL K I),
      glReindex (toIx I).symm (asGL K (ixOf I).E g) = asGL K I g := by
  eventually M =>
  intro _ I _ _ _ _ _ g
  apply Units.ext
  rw [glReindex_val]
  lin_transfer
  rfl

lin_rule asGL_toIx, asGL_toIx_symm

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
