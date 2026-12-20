module
public import OAI.NumberTheory.BSD.MRP.Bank
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-! # Additional operations on banks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj

variable {C : Stage} {ι : Type} [C.Tensor]

namespace Bank.End.RankLE

variable {B : Bank C ι} {x y : B.End} {r s : ℝ}

theorem mono (hx : x.RankLE r) (h : r ≤ s) : x.RankLE s := fun i j =>
  (hx i j).trans (mul_le_mul_of_nonneg_right h (B.pair i j).vol_nonneg)

theorem one (x : B.End) : x.RankLE 1 := fun i j =>
  (x i j).rk_le_src.trans_eq (one_mul _).symm

theorem zero : (0 : B.End).RankLE 0 := fun _ _ =>
  Hom.rk_zero.trans_le (zero_mul _).symm.le

theorem neg (hx : x.RankLE r) : (-x).RankLE r := fun i j =>
  (x i j).rk_neg.trans_le (hx i j)

theorem add (hx : x.RankLE r) (hy : y.RankLE s) : (x+y).RankLE (r+s) := fun i j =>
  (Hom.rk_add_le _ _).trans ((add_le_add (hx i j) (hy i j)).trans_eq (add_mul ..).symm)

theorem sub (hx : x.RankLE r) (hy : y.RankLE s) : (x-y).RankLE (r+s) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul_left (hx : x.RankLE r) (y : B.End) : (y*x).RankLE r := fun i j =>
  (Hom.rk_mul_le_right _ _).trans (hx i j)

theorem mul_right (hx : x.RankLE r) (y : B.End) : (x*y).RankLE r := fun i j =>
  (Hom.rk_mul_le_left _ _).trans (hx i j)

end Bank.End.RankLE

variable [C.TensorVol] (B : Bank C ι) (X : C.Obj) (h : 0 < X.vol)

/-- Tensor each left object, spectator first. -/
@[implicit_reducible] def Bank.tensorLeft (h : 0 < X.vol) : Bank C ι where
  left i := X ⊗ₒ B.left i
  right := B.right
  left_pos i := by simpa using mul_pos h (B.left_pos i)
  right_pos := B.right_pos

/-- Tensor each right object, spectator last. -/
@[implicit_reducible] def Bank.tensorRight (h : 0 < X.vol) : Bank C ι where
  left := B.left
  right j := B.right j ⊗ₒ X
  left_pos := B.left_pos
  right_pos j := by simpa using mul_pos (B.right_pos j) h

def Enlarge.tensorLeft : Enlarge B (B.tensorLeft X h) where
  left _ := Slot.right _ _
  right _ := Slot.id _

def Enlarge.tensorRight : Enlarge B (B.tensorRight X h) where
  left _ := Slot.id _
  right _ := Slot.left _ _

end OAI.NumberTheory.BSD.MRP
