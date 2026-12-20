module

public import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Metric bounds for tensor rectangles of cuts

Reformulations of the gap formulas in `CutFlat` when the cuts carry
the rank metric.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

open HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict]
variable {X Y : C.Obj} (U U' : X.Cut) (V V' : Y.Cut)

theorem dist_tens_left :
    dist (U ⊗ₛ V) (U' ⊗ₛ V) = dist U U' * len V := by
  change d1 (U ⊗ₛ V) (U' ⊗ₛ V) = d1 U U' * len V
  simp only [d1_eq, gap_tens_left, add_mul]

theorem dist_tens_right :
    dist (U ⊗ₛ V) (U ⊗ₛ V') = len U * dist V V' := by
  change d1 (U ⊗ₛ V) (U ⊗ₛ V') = len U * d1 V V'
  simp only [d1_eq, gap_tens_right, mul_add]

theorem dist_tens_le :
    dist (U ⊗ₛ V) (U' ⊗ₛ V') ≤ dist U U' * Y.vol + X.vol * dist V V' := by
  refine (dist_triangle _ (U' ⊗ₛ V) _).trans ?_
  rw [dist_tens_left, dist_tens_right]
  exact add_le_add (mul_le_mul_of_nonneg_left V.len_le_vol dist_nonneg)
    (mul_le_mul_of_nonneg_right U'.len_le_vol dist_nonneg)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
