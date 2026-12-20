module

public import OAI.NumberTheory.BSD.C11.D.Random.Core
public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Unary and binary comparisons of rows
-/

public section

namespace OAI.NumberTheory.BSD.C11.D

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y : C.Obj} {T : Type}

@[expose] def Row.Same (R S : Row T X) : Prop :=
  ∃ i : R.W ≅ₒ S.W, ∀ t, S.eval t ∘ₒ i.hom = R.eval t

lemma Wing.value_same [C.Full] [AddCommGroup T] {A B : Wing T X}
    (h : ∀ H, (A.row H).Same (B.row H)) : A.value = B.value := by
  have ht : A.tau = B.tau := by
    funext H U
    obtain ⟨i, hi⟩ := h H
    unfold tau Row.thru Row.sec
    simp only [← hi, Hom.comp_comap, ← Hom.comap_iInf]
    rw [← Hom.len_map_of_injective i.injective, Hom.map_comap_of_surjective i.surjective]
  unfold value
  rw [ht]

/-- A product of rows preserving evaluation. -/
@[expose] def Row.Product [C.Tensor] (A : Row T X) (B : Row T Y) (D : Row T (X ⊗ₒ Y)) : Prop :=
  ∃ m : A.W ⊗ₒ B.W ⟶ₒ D.W, ∀ t, D.eval t ∘ₒ m = A.eval t ⊗ₕ B.eval t

end OAI.NumberTheory.BSD.C11.D
