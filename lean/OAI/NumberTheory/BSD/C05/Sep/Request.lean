module

public import OAI.NumberTheory.BSD.C02.Slot
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open BSD.C02 (Slot)
open Fintype (card)

structure Schedule where
  K : ℝ
  one_le : 1 ≤ K
  minCard : ℝ → ℕ

theorem Schedule.pos (s : Schedule) : 0 < s.K :=
  lt_of_lt_of_le zero_lt_one s.one_le

/-- Test on `k` copies of `D`. The matrix acts on column vectors. -/
structure Gate (D : Slot) where
  k : Slot
  small : card k ≤ card D
  mat : Matrix (k × D) (k × D) ℚ
  bij : Function.Bijective mat.mulVec

def Gate.err {D : Slot} (g : Gate D) : ℝ :=
  Real.sqrt (Real.log (card g.k) / Real.log (card D))

structure Request where
  ε : ℝ
  ε_pos : 0 < ε
  D : Slot
  large : 2 ≤ card D
  power : ∃ b : ℕ, card D = 2 ^ b
  gate : Fin 3 → Gate D

def Schedule.Allows (s : Schedule) (r : Request) : Prop :=
  s.minCard r.ε ≤ card r.D

namespace Gate

open scoped Classical

def sw (D : Slot) : Matrix (D × D) (D × D) ℚ :=
  Matrix.of (fun i j => if j = i.swap then 1 else 0)

theorem sw_mulVec (D : Slot) (x : D × D → ℚ) (i : D × D) :
    (sw D).mulVec x i = x i.swap := by
  simp [sw, Matrix.mulVec, dotProduct]

/-- Swap the two indices, also called transposition. -/
@[implicit_reducible] def swap (D : Slot) : Gate D where
  k := D
  small := le_rfl
  mat := sw D
  bij := by
    apply Function.Involutive.bijective
    intro x
    funext i
    rw [sw_mulVec, sw_mulVec, Prod.swap_swap]

theorem swap_mat (D : Slot) [DecidableEq D] (i j : D × D) :
    (swap D).mat i j = if j = i.swap then 1 else 0 := by
  by_cases h : j = i.swap <;> simp [swap, sw, h]

theorem swap_mulVec (D : Slot) (x : D × D → ℚ) (i : D × D) :
    (swap D).mat.mulVec x i = x i.swap :=
  sw_mulVec ..

end Gate
end OAI.NumberTheory.BSD.Sep
