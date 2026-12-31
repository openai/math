module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Postcomposing embeddings

For a field algebraic over ℚ (typically a number field), its embeddings in a splitting field
are unchanged by enlarging the latter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

noncomputable section

variable (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {A B : Type*} [Field A] [CharZero A] [IsAlgClosed A] [Field B] [CharZero B]

theorem embComp_bijective (ι : A →+* B) :
    Function.Bijective (fun τ : F →+* A => ι.comp τ) := by
  let := ι.toAlgebra
  let e : (F →+* A) ≃ (F →+* B) :=
    (RingHom.equivRatAlgHom F A).trans <|
      (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits B A (fun _ => IsAlgClosed.splits _)).trans
      (RingHom.equivRatAlgHom F B).symm
  exact e.bijective

/-- Bijection on embeddings by postcomposition. -/
def embComp (ι : A →+* B) : (F →+* A) ≃ (F →+* B) :=
  Equiv.ofBijective _ (embComp_bijective F ι)

@[simp] lemma embComp_apply (ι : A →+* B) (τ : F →+* A) :
    embComp F ι τ = ι.comp τ := rfl

@[simp] lemma comp_embComp_symm (ι : A →+* B) (τ : F →+* B) :
    ι.comp ((embComp F ι).symm τ) = τ :=
  (embComp F ι).apply_symm_apply τ

@[simp] lemma comp_embComp_symm_apply (ι : A →+* B) (τ : F →+* B) (x : F) :
    ι ((embComp F ι).symm τ x) = τ x :=
  DFunLike.congr_fun (comp_embComp_symm F ι τ) x

/-- Conjugation on embeddings for a comparison with ℂ. -/
def embConj (ι : A →+* ℂ) : Equiv.Perm (F →+* A) :=
  (embComp F ((starRingEnd ℂ).comp ι)).trans (embComp F ι).symm

@[simp] lemma map_embConj (ι : A →+* ℂ) (τ : F →+* A) (x : F) :
    ι (embConj F ι τ x) = conj (ι (τ x)) := by
  simp [embConj]

@[simp] lemma embConj_twice (ι : A →+* ℂ) (τ : F →+* A) :
    embConj F ι (embConj F ι τ) = τ := by
  ext x
  apply ι.injective
  simp

end
end OAI.NumberTheory.Langlands
