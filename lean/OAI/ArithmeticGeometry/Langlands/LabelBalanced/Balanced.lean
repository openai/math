module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.CMField

/-!
# Balanced labels

For constructing rank-one algebraic Hecke characters. We impose the balancing condition for
all conjugate pairs of embeddings (for all comparisons simultaneously). This formulation
lets us do the construction over a not-necessarily-CM number field, without changing fields.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands

open NumberField
open scoped ComplexConjugate

variable {F A : Type*} [Field F] [Field A]

/-- Conjugate sums constant, equal to `w` (**arithmetic** weight convention).

Used with `A` an algebraically closed coefficient field admitting a complex embedding. -/
def LabelBalanced (k : (F →+* A) → ℤ) (w : ℤ) : Prop :=
  ∀ (ι : A →+* ℂ) (τ υ : F →+* A), (∀ x, ι (υ x) = conj (ι (τ x))) → k τ + k υ = w

namespace LabelBalanced

variable {k : (F →+* A) → ℤ} {w : ℤ}

lemma of_cm [NumberField F] [IsCMField F]
    (h : ∀ τ, k τ + k (τ.comp (IsCMField.complexConj F).toRingEquiv.toRingHom) = w) :
    LabelBalanced k w := by
  intro ι τ υ he
  have eq : υ = τ.comp (IsCMField.complexConj F).toRingEquiv.toRingHom := by
    ext x
    apply ι.injective
    rw [he]
    exact (IsCMField.complexEmbedding_complexConj F (ι.comp τ) x).symm
  rw [eq]
  exact h τ

lemma restrict {L : Type*} [Field L] (h : LabelBalanced k w) (j : F →+* L) :
    LabelBalanced (fun τ => k (τ.comp j)) w :=
  fun ι _ _ he => h ι _ _ fun _ => he _

end LabelBalanced
end OAI.ArithmeticGeometry.Langlands
