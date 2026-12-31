module

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Loss
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Finite tests controlling leakage
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y Z : C}
variable [Tensor C] [TensorMeasured C]

private theorem keep {I : Type} [Fintype I] {U : I → C}
    (a : ∀ i, Mor Y (U i)) (S : Sb Y) (h : (bipro.lift a).ker ≤ S)
    (f : Mor X (Z ⊗ₒ Y)) :
    (len C).rk (f ≫ₐ Z ◁ₐ S.proj) ≤ ∑ i, (len C).rk (f ≫ₐ Z ◁ₐ a i) := by
  have he : ((tLeft Z).map (bipro.lift a)).ker ≤ ((tLeft Z).map S.proj).ker := by
    simp only [← (tLeft_exact Z).sub_ker, Sb.ker_proj]
    exact (tLeft Z).sub_mono h
  have he' : (f ≫ₐ Z ◁ₐ (bipro.lift a)).ker ≤ (f ≫ₐ Z ◁ₐ S.proj).ker := by
    rw [Mor.ker_seq, Mor.ker_seq]
    exact f.pull_mono he
  refine ((len C).rk_le_of_ker_le he').trans ?_
  simp only [bipro.lift_eq_sum, tMap_sum, Mor.seq_sum, wl_seq, ← Mor.seq_assoc]
  refine (rk_sum_le ..).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact (len C).rk_seq_le_left _ _

/-- If the goal follows from destination conditions and finite arrow tests,
and a tuple passes the tests, then net leakage is bounded by destination leakage. -/
theorem loss_tests {I J : Type} [Fintype I] [Fintype J] {U : J → C}
    (q : ∀ j, Mor (Vec I Y) (U j)) (B : I → Sb Y) (S : Sb (Vec I Y))
    (h : ∀ v, (∀ i, proj Y i v ∈ B i) → (∀ j, q j v = 0) → v ∈ S)
    {D : C} (f : I → Mor (X ⊗ₒ D) (Z ⊗ₒ Y))
    (pass : ∀ j, wrap f ≫ₐ Z ◁ₐ q j = 0) (A : Sb D) :
    loss (wrap f) A S ≤ ∑ i, loss (f i) A (B i) := by
  let a (k : I ⊕ J) : Mor (Vec I Y) (Sum.elim (fun i => (B i).quot) U k) :=
    match k with
    | .inl i => proj Y i ≫ₐ (B i).proj
    | .inr j => q j
  have h₀ : (bipro.lift a).ker ≤ S := by
    intro v hv
    have e (k) : a k v = 0 := by
      rw [← bipro.lift_proj a k, Mor.seq_apply, (Mor.mem_ker.mp hv), Mor.map_zero]
    exact h v (fun i => (B i).proj_eq_zero.mp (by rw [← Mor.seq_apply]; exact e (.inl i))) (fun j => e (.inr j))
  simp only [cost_eq]
  rw [← Mor.seq_assoc]
  refine (keep a S h₀ _).trans ?_
  rw [Fintype.sum_sum_type]
  refine le_trans (add_le_add ?_ ?_) (add_zero _).le
  · refine Finset.sum_le_sum fun i _ => ?_
    change (len C).rk (_ ≫ₐ Z ◁ₐ (proj Y i ≫ₐ (B i).proj)) ≤ _
    rw [wl_seq, Mor.seq_assoc, ← Mor.seq_assoc (wrap f), wrap_proj]
  · refine le_of_eq (Finset.sum_eq_zero (fun j _ => ?_))
    change (len C).rk (_ ≫ₐ Z ◁ₐ q j) = 0
    rw [Mor.seq_assoc, pass, Mor.seq_zero, Length.rk_zero]

end OAI.ArithmeticGeometry.Langlands.Script.Generic
