module
public import OAI.NumberTheory.BSD.C08.Slot.Action

public section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorVol]
variable {X Y : C.Obj} (p : Slot X Y) {r : ℝ}

include p in
theorem vol_eq_mul_div : Y.vol = X.vol * (Y.vol / X.vol) := by
  by_cases h : X.vol = 0
  · rw [p.vol, h, zero_mul, zero_mul]
  exact (mul_div_cancel₀ _ h).symm

variable [C.Strict]

theorem len_cut_of_vol (h : Y.vol = X.vol * r) (U : X.Cut) :
    len (p.cut U) = len U * r := by
  rw [len_cut]
  by_cases hz : X.vol = 0
  · have : len U = 0 := le_antisymm (U.len_le_vol.trans hz.le) U.len_nonneg
    rw [this, zero_mul, zero_mul]
  rw [mul_left_cancel₀ hz (p.vol.symm.trans h)]

variable [C.TensorFlat]

theorem gap_cut_of_vol (h : Y.vol = X.vol * r) (U V : X.Cut) :
    gap (p.cut U) (p.cut V) = gap U V * r := by
  rw [gap, gap, ← cut_inf, p.len_cut_of_vol h, p.len_cut_of_vol h, sub_mul]

theorem d1_cut_of_vol (h : Y.vol = X.vol * r) (U V : X.Cut) :
    d1 (p.cut U) (p.cut V) = d1 U V * r := by
  rw [d1, d1, p.gap_cut_of_vol h, p.gap_cut_of_vol h, add_mul]

theorem dist_cut_of_vol (h : Y.vol = X.vol * r) (U V : X.Cut) :
    dist (p.cut U) (p.cut V) = dist U V * r :=
  p.d1_cut_of_vol h U V

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
