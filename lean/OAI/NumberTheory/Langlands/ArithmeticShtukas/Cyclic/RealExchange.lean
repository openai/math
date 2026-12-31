module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Realizes
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TensorBasic

/-!
# Flip and contexts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)]
  [CorrMatrix p k n E]

lemma realizes_swap {α : Corr p k (A ++ B) (B ++ A)} (deg : α.HasDegree 0)
    (loc : ∀ a b i, Corr.loc α i (a ⊕ₜ b) = if i = b ⊕ₜ a then 1 else 0) :
    Realizes α (swap A B) := by
  refine ⟨.of deg (by rw [wordDim_append, wordDim_append]; omega), fun i j => ?_⟩
  obtain ⟨a, b, rfl⟩ := split j
  rw [loc, swap_apply]
  split
  · subst i
    rw [Rat.cast_one, one_mul]
    apply (eq_div_iff (basis_ne (Fix.z_injective _) _)).2
    rw [one_mul, basis_join, basis_join, mul_comm]
  · simp

variable [ChainOrientation p k n E] [CorrMatrixLaws p k n E]

lemma Realizes.right {α : Corr p k A B} {f} (ha : Realizes α f) :
    Realizes (Corr.right C α) (Cyclic.tensor f 1) := by
  convert ha.tensor (realizes_id (A := C)) using 1
  have d := ha.mid.degree
  apply CorrMatrixLaws.inj (Corr.right_degree d)
    (by simpa only [add_zero] using (Corr.tensor_degree d (Corr.id_degree (u := C))))
  ext i j
  obtain ⟨b, b', rfl⟩ := split i
  obtain ⟨a, a', rfl⟩ := split j
  rw [Corr.loc_right d, Corr.loc_tensor d Corr.id_degree, Corr.loc_id, Matrix.one_apply]
  split <;> simp

lemma Realizes.left {α : Corr p k A B} {f} (ha : Realizes α f) :
    Realizes (Corr.left C α) (Cyclic.tensor 1 f) := by
  convert (realizes_id (A := C)).tensor ha using 1
  have d := ha.mid.degree
  apply CorrMatrixLaws.inj (Corr.left_degree d)
    (by simpa only [zero_add] using (Corr.tensor_degree (Corr.id_degree (u := C)) d))
  ext i j
  obtain ⟨b, b', rfl⟩ := split i
  obtain ⟨a, a', rfl⟩ := split j
  rw [Corr.loc_left d, Corr.loc_tensor Corr.id_degree d, Corr.loc_id, Matrix.one_apply]
  split <;> simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
