module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Pushout over the integers

Removing diamonds of integer algebra structures, to use the chip tensor API.
-/

@[expose] public section

namespace OAI.Algebra.Langlands

variable (A B P : Type*) [CommRing A] [CommRing B] [CommRing P] [Algebra A P] [Algebra B P]

/-- Using canonical integer algebra structures from commutative ring structures. -/
abbrev IntPushout : Prop :=
  Algebra.IsPushout ℤ A B P

theorem IntPushout.of [a : Algebra ℤ A] [b : Algebra ℤ B] [p : Algebra ℤ P]
    (h : ∃ h₁ h₂, @Algebra.IsPushout ℤ A _ _ a B P _ _ b _ _ p h₁ h₂) : IntPushout A B P := by
  have ha : a = Ring.toIntAlgebra A := Subsingleton.elim ..
  have hb : b = Ring.toIntAlgebra B := Subsingleton.elim ..
  have hp : p = Ring.toIntAlgebra P := Subsingleton.elim ..
  subst a; subst b; subst p
  obtain ⟨_, _, h⟩ := h; exact h

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open scoped TensorProduct

theorem IntPushout.flip :
    IntPushout A B (B ⊗[ℤ] A) :=
  .of _ _ _ ⟨_, _, TensorProduct.isPushout'⟩

theorem IntPushout.tensor :
    IntPushout A B (A ⊗[ℤ] B) :=
  .of _ _ _ ⟨_, _, TensorProduct.isPushout⟩

end OAI.Algebra.Langlands
