module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Cut

/-!
# Changing basis in families
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]
variable {B : Type} [Fintype B] [DecidableEq B]

lemma linked_matrix (x y : B → M) (T : Matrix B B A) (unit : IsUnit T)
    (h : ∀ a, y a = ∑ b, T a b • x b) : linked A x y := by
  intro S
  constructor
  · intro hx a
    rw [h]
    exact S.sum_mem fun _ _ => S.smul_mem _ (hx _)
  let U : Matrix B B A := ↑unit.unit⁻¹
  have eq : U * T = 1 := unit.unit.inv_val
  have h' a : ∑ b, U a b • y b = x a := by
    simp only [h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,eq,Matrix.one_apply]
    simp [ite_smul]
  intro hy a
  rw [← h']
  exact S.sum_mem fun _ _ => S.smul_mem _ (hy _)


lemma linked_columns {C : Type} (x y : B → C → A) (T : C → Matrix B B A)
    (unit : ∀ j, IsUnit (T j)) (h : ∀ a j, y a j = ∑ b, T j a b * x b j) :
    linked (C → A) x y := by
  let mk (U : C → Matrix B B A) := Matrix.of fun a b j => U j a b
  apply linked_matrix x y (mk T)
  · have eq U V (h : ∀ j, U j * V j = (1 : Matrix B B A)) : mk U * mk V = 1 := by
      ext a b j
      simp only [Matrix.mul_apply,mk,Matrix.of_apply,Finset.sum_apply,Pi.mul_apply]
      rw [← Matrix.mul_apply,h,Matrix.one_apply,Matrix.one_apply]
      split <;> rfl
    exact ⟨⟨mk T,mk (fun j => ↑(unit j).unit⁻¹),
      eq _ _ (fun j => (unit j).unit.val_inv),
      eq _ _ (fun j => (unit j).unit.inv_val)⟩,rfl⟩
  · intro a
    funext j
    rw [Finset.sum_apply]
    exact h _ _

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
