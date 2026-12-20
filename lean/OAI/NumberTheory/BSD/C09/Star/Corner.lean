module

public import OAI.NumberTheory.BSD.Cat.Grid.DegDefs
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Rect.Grid

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

/-- Put `m = len l - len n` (focus mass). Comparand `len l * b` will be
very close to `t * m`. The tail is `callBetween n l (t - b)`. -/
theorem corner_call_lower (g : R.Grid D E F) {x y : L} {n l : M}
    (hx : D.reg x) (hn : E.reg n) (hl : E.reg l) (hy : y ≤ x) (hnl : n ≤ l)
    (hm : len n < len l) (b t : ℝ) :
    (len l - len n) * D.callOn y (-t) ≤
      F.callOn (R.corner y x n l) (-b) +
        len x * (E.callBetween n l (t - b) - E.d l + (t * (len l - len n) - b * len l)) -
        len n * D.d x := by
  rw [← le_div_iff₀' (sub_pos.mpr hm)]
  apply D.callOn_le
  intro z hz hzy
  rw [le_div_iff₀' (sub_pos.mpr hm)]
  have hzx := hzy.trans hy
  have hp := F.le_callOn (g.reg_corner hz hx hn hl)
    (R.corner_mono hzy le_rfl le_rfl le_rfl) (-b)
  rw [g.d_corner hzx hnl hz hx hn hl,
    R.len_corner hzx hnl, g.d_box hz hl, g.d_box hx hn, g.d_box hz hn] at hp
  have htail : (len x - len z) * (E.d l - E.d n - (t - b) * (len l - len n)) ≤
      len x * E.callBetween n l (t - b) :=
    (mul_le_mul_of_nonneg_left
      (E.le_callBetween hl hnl le_rfl _) (sub_nonneg.mpr (len_mono hzx))).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (len_nonneg z)) (E.callBetween_nonneg hn hnl _))
  linear_combination hp + htail

end OAI.NumberTheory.BSD.Rect.Grid
