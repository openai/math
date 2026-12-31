module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook

/-!
# Solo restoration

The quadratic moments would change at leading order when
other powers are adjusted. In each group we choose "Solo"
stations, whose powers can be adjusted to compensate for this.
Their essential property is that certain polynomial
measurements can be interpolated (over the whole belt)
from their readings at the Solo stations. Here is the
specification for that interpolation. See ADS jbelt,
"Compensation of the quadratic moments".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

/-- Window for interpolation. -/
structure Stage.OnBelt (s : Stage) (r : Reed) : Prop where
  charge : Price (-s.bandN) r.q
  low : Low 0 r.q
  level : Price (-s.bandN) r.level
  position : Price (-s.belt - 2 * s.bandN) r.B
  spin : r.spin = 1 ∨ r.spin = -1

namespace Book

/-- `F r i` is a weight used to reproduce the evaluation at `r`
from evaluations on the Solo team. -/
structure Restores (b : Book) (s : Stage) (crew : Team)
    (F : Reed → b.Wave → K) : Prop where
  lifts : LiftsOn (Function.uncurry F) {z | s.OnBelt z.1}
  support (r : Reed) (i : b.Wave) : s.OnBelt r → F r i ≠ 0 →
    b.team i = crew ∧ (b.reed s i).spin = r.spin

  price (r : Reed) (i : b.Wave) : s.OnBelt r → Price (-s.ny (s.v 230.1)) (F r i)
  reproduce (P : MvPolynomial (Fin 4) KC) (r : Reed) :
    P.totalDegree ≤ s.m.v 230.08 → s.OnBelt r →
    P.eval (fun i => (r.args i : KC)) =
    ∫ᶻ i, (F r i : KC) * P.eval (fun j => ((b.reed s i).args j : KC)) ∂tabZ b.Wave

end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
