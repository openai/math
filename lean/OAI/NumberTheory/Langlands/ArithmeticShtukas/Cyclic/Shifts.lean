module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Kit

/-!
# Shifts on natural endomorphisms

Fix a tensor kit. A natural endomorphism of the underlying vector spaces of
the words (natural with respect to all morphisms in the kit) has shifts:
insert extra factors at the start of every word and take a fixed submatrix.
We study the shifts as operators on the space of all such endomorphisms.

Used to show natural endomorphisms are obtained by applying a linear
functional on the matrix coefficients of the representations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

variable {n : ℕ} {E : Type}

/-- Naturality for a family of endomorphisms of all words. -/
def Natural (F : Family n E) (Q : ∀ A : Word n E, Mat A A ℂ) : Prop :=
  ∀ ⦃A B⦄ ⦃f⦄, f ∈ F A B → Q B * f = f * Q A

/-- Space of natural endomorphisms. -/
def naturals (F : Family n E) : Submodule ℂ (∀ A : Word n E, Mat A A ℂ) where
  carrier := {Q | Natural F Q}
  zero_mem' := by intro A B f _; simp
  add_mem' {Q R} (h : Natural F Q) (k : Natural F R) := by
    intro A B f hf
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_mul, Matrix.mul_add, h hf, k hf]
  smul_mem' c Q (h : Natural F Q) := by
    intro A B f hf
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, h hf]

variable {F : Family n E} {A B : Word n E}

lemma natural_mem (Q : naturals F) : Natural F Q.val := Q.property

lemma natural_cast (Q : naturals F) (h : A = B) (i j) :
    Q.val B (Idxs.cast h i) (Idxs.cast h j) = Q.val A i j := by cases h; rfl

/-- Read an entry. -/
def entry {F : Family n E} (A : Word n E) (i j : Idxs A) : naturals F →ₗ[ℂ] ℂ where
  toFun Q := Q.val A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma op_ext {f g : Module.End ℂ (naturals F)}
    (h : ∀ Q A i j, entry A i j (f Q) = entry A i j (g Q)) : f = g :=
  LinearMap.ext (fun Q => Subtype.ext (funext (fun A => Matrix.ext (h Q A))))

variable [NeZero n] (K : TensorKit F)

/-- Shift operator indexed by a word and two indices. -/
def shift (K : TensorKit F) (i j : Idxs A) : Module.End ℂ (naturals F) where
  toFun Q := ⟨fun W => Matrix.of fun a b => Q.val (A ++ W) (i ⊕ₜ a) (j ⊕ₜ b), by
    intro U V f hf
    ext a b
    have h := natural_mem Q (K.tensor (K.one (A := A)) hf)
    have e := Matrix.ext_iff.mpr h (i ⊕ₜ a) (j ⊕ₜ b)
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_join, sum_join] at e
    simpa [tensor_apply, Matrix.one_apply, Matrix.mul_apply] using e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma entry_shift (Q : naturals F) (i j : Idxs A) (W : Word n E) (a b) :
    entry W a b (shift K i j Q) = entry (A ++ W) (i ⊕ₜ a) (j ⊕ₜ b) Q := rfl

lemma entry_empty_shift (Q : naturals F) (i j : Idxs A) :
    entry [] Idxs.empty Idxs.empty (shift K i j Q) = Q.val A i j := by
  rw [entry_shift]
  have h (i : Idxs A) :
      i ⊕ₜ Idxs.empty = Idxs.cast (List.append_nil A).symm i := by
    apply Idxs.coords_injective
    simp
  rw [h, h]
  exact natural_cast ..

lemma shift_empty (i j : Idxs ([] : Word n E)) : shift K i j = 1 := by
  apply op_ext
  intro Q W a b
  have h (i : Idxs []) (a : Idxs W) : i ⊕ₜ a = a := by
    apply Idxs.coords_injective
    simp only [Idxs.coords_join, Idxs.coords_nil]
    rfl
  rw [entry_shift, h, h]
  rfl

lemma shift_join (i j : Idxs A) (k l : Idxs B) :
    shift K (i ⊕ₜ k) (j ⊕ₜ l) = shift K k l * shift K i j := by
  apply op_ext
  intro Q W a b
  have h (i : Idxs A) (k : Idxs B) (a : Idxs W) :
      i ⊕ₜ k ⊕ₜ a = Idxs.cast (List.append_assoc ..).symm (i ⊕ₜ (k ⊕ₜ a)) := by
    apply Idxs.coords_injective
    simp
  rw [Module.End.mul_apply, entry_shift, entry_shift, entry_shift, h, h]
  exact natural_cast ..

lemma shift_natural {f : Mat A B ℂ} (hf : f ∈ F A B) (b a) :
    (∑ b', f b' a • shift K b b') = ∑ a', f b a' • shift K a' a := by
  apply op_ext
  intro Q W i j
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, entry_shift,
    smul_eq_mul]
  have h := natural_mem Q (K.tensor hf (K.one (A := W)))
  have e := Matrix.ext_iff.mpr h (b ⊕ₜ i) (a ⊕ₜ j)
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_join, sum_join] at e
  simp [tensor_apply, Matrix.one_apply] at e
  conv_lhs => enter [2, x]; rw [mul_comm]
  exact e

lemma shift_comm {A B : Word n E} (h : swap A B ∈ F _ _)
    (i j : Idxs A) (k l : Idxs B) :
    shift K i j * shift K k l = shift K k l * shift K i j := by
  have e := shift_natural K h (k ⊕ₜ i) (j ⊕ₜ l)
  rw [sum_join, sum_join] at e
  simpa [swap_apply, ite_and, shift_join] using e

lemma shift_cup (h : cup A ∈ F _ _) (i j : Idxs A) :
    (∑ k, shift K i k * shift K (Idxs.dual A j) (Idxs.dual A k)) =
      if i = j then 1 else 0 := by
  have e := shift_natural K h (Idxs.dual A j ⊕ₜ i) Idxs.empty
  rw [sum_empty, sum_join, ← (Idxs.dual A).sum_comp] at e
  simpa [cup_apply, shift_join, shift_empty, @eq_comm _ j i] using e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
