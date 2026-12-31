module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Stack
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank upper bound and box normalization
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {X Y Z B B' B'' : C}

namespace Stack

open CategoryTheory.Langlands

open Leg

variable [Abel C] [Measured C]
variable [TensorMeasured C]

theorem size (X Y Z : C) (n : ℕ) :
    len C (box X Y Z n) = (len C (bip X Y)) ^ n * len C Z := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    exact (len_tObj (bip X Y) (box X Y Z n)).trans
      (by rw [ih, pow_succ', mul_assoc])

theorem normalize [AllLengths C] (hw : 0 < len C (bip X Y)) (n : ℕ) :
    ∃ Z : C, 0 < len C Z ∧ len C (box X Y Z n) = 1 := by
  obtain ⟨Z,h⟩ := AllLengths.exists_len (C := C)
    ((len C (bip X Y)) ^ n)⁻¹ (by positivity)
  exact ⟨Z, by rw [h]; positivity, by rw [size, h, mul_inv_cancel₀ (by positivity)]⟩

variable (a : Mor (X ⊗ₒ B) (Y ⊗ₒ B'))

theorem rank_step (p : Mor (Z ⊗ₒ B) (Z ⊗ₒ B')) :
    (len C).rk (step a p) ≤
      len C (bip X Y) * (len C).rk p + len C Z * (len C).rk a := by
  rw [step, pack, (len C).rk_epic_seq (IsoA.hom_epic _),
    (len C).rk_seq_monic _ (IsoA.inv_monic _)]
  refine ((len C).rk_add_le ..).trans (add_le_add ?_ ?_)
  · rw [rk_tensor_map, (len C).rk_aid]
  rw [rise, slide_eq]
  simp only [Mor.seq_assoc]
  refine ((len C).rk_seq_le_right ..).trans (((len C).rk_seq_le_right ..).trans
    (((len C).rk_seq_le_left ..).trans ?_))
  rw [rk_tensor_map, (len C).rk_aid]

theorem cost (Z : C) (n : ℕ) :
    len C (bip X Y) * (len C).rk (run Z n a) ≤
      n * len C (box X Y Z n) * (len C).rk a := by
  induction n with
  | zero =>
    rw [show run Z 0 a = 0 from rfl, (len C).rk_zero, Nat.cast_zero, zero_mul, zero_mul, mul_zero]
  | succ n ih =>
    change _ * (len C).rk (step _ (run Z n a)) ≤
      _ * len C (bip X Y ⊗ₒ box X Y Z n) * _
    refine (mul_le_mul_of_nonneg_left ((rank_step ..).trans
      (add_le_add ih le_rfl)) ((len C).nonneg _)).trans ?_
    rw [len_tObj, Nat.cast_succ, add_mul, one_mul, add_mul, mul_add]
    apply le_of_eq
    ac_rfl

end Stack

end OAI.ArithmeticGeometry.Langlands.Script.Generic
