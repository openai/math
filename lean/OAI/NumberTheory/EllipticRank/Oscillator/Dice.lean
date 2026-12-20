module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open NSA
set_option synthInstance.maxSize 4096

@[internal] def Dice (n : ℕˢ) : Obj := ★(Fin n → Bool)

namespace Dice
variable {n : ℕˢ}

instance : HFinite (Dice n) := by standardize; infer_instance
instance : Nonempty (Dice n) := by standardize; infer_instance

theorem card (n : ℕˢ) : hcard (Dice n) = 2 ^ n := by
  standardize
  simp [Nat.card_eq_fintype_card]

@[internal] def blank : Dice n := ★(fun _ => false)
@[internal] def turn (x : Dice n) : Dice n ⟶ᵢ Dice n :=
  ★(fun y i => x i ^^ y i)

@[simp] theorem turn_twice (x y : Dice n) : turn x (turn x y) = y := by
  standardize
  funext i
  simp

theorem turn_inv (x : Dice n) : Function.Involutive (turn x) := turn_twice x

theorem turn_comm (x y : Dice n) : turn x y = turn y x := by
  standardize
  funext i
  exact Bool.xor_comm ..

theorem turn_assoc (x y z : Dice n) :
    turn (turn x y) z = turn x (turn y z) := by
  standardize
  funext i
  exact Bool.xor_assoc ..

@[simp] theorem turn_blank (x : Dice n) : turn blank x = x := by standardize; simp
@[simp] theorem turn_self (x : Dice n) : turn x x = blank := by standardize; simp

@[internal] def plain (x : Dice n) (k : ℕˢ) : Prop :=
  ★(∀ i : Fin n, i.val = k → x i = false)

@[internal] def single (k : ℕˢ) : Dice n := ★(fun i => decide (i.val = k))
abbrev switch (k : ℕˢ) := turn (single (n:=n) k)

@[internal] def fore (x : Dice n) (k : ℕˢ) : Dice n :=
  ★(fun i => if i.val < k then x i else false)

@[simp] theorem fore_zero (x : Dice n) : fore x 0 = blank := by standardize; simp
@[simp] theorem fore_end (x : Dice n) : fore x n = x := by standardize; simp

theorem fore_plain (x : Dice n) (k : ℕˢ) (h : plain x k) :
    fore x (k+1) = fore x k := by
  standardize with h
  funext i
  split_ifs <;> first | rfl | omega | exact h i (by omega)

theorem fore_busy (x : Dice n) (k : ℕˢ) (h : ¬ plain x k) :
    fore x (k+1) = switch k (fore x k) := by
  standardize with h
  push Not at h
  obtain ⟨j,rfl,h⟩ := h
  funext i
  by_cases e : i = j
  · simp [e,h]
  simp only [show (i.val = j.val) = False by exact eq_false (e <| Fin.ext ·)]
  simp [show i.val < j.val + 1 ↔ i.val < j.val by omega]

@[legal] theorem legal_turn : Legal (@turn n) := by legal
@[legal] theorem legal_fore : Legal (@fore n) := by legal

end Dice
end OAI.NumberTheory.RankCircuits.Butterfly
