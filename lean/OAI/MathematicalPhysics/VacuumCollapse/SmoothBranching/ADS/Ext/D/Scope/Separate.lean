module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency

/-!
# Higher annular zones separate from transition waves

Nominal year survey, versus its guest packet for the transition
to the next year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false

public section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

theorem separate (h : Hall K) (s : Slip) {b : K} (hb : Fuzzy s.dial.a b) :
    Disjoint (above h.ann b) (G.area h s) := by
  rw [Set.disjoint_left]
  intro x hx gx
  have bounds : h.ann.level x ≤ 5 * s.nextDial.W := by
    apply le_trans (le_abs_self _)
    simpa only [Hall.level, map_one, show (4 : K) + 1 = 5 by norm_num] using gx.2 1 one_pos
  have test := ((hb.trans hx).trans_right bounds).two_mul
    (mul_nonneg (by norm_num) s.nextScale.W_pos.le)
  linarith only [test, s.next_Hdiam_a, s.next_W_Hdiam, s.nextScale.W_pos]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
