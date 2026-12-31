module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Exterior through period-wide completion

Trace interface of the output in the body chart, through and including
the wall. This is *outside* the photon screen with a small retreat; the
inner completion is separate.

* Coordinates `(s,x)`, `χ = |x|`, wall at π/2, future orientation.
* For compact scales (`χ = O(m)`), round variables `(t,X) = (s,x)/m`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra

/-- Exterior carrier (after passage to exact vacuum). -/
class Outer [Request] [Design] [Scene] where
  /-- Compactified metric (defining function `cos χ`). -/
  g : Hy (V 4 → Mat 4 4)
  /-- Mass parameter on compact scale. -/
  mass : Hy ℝ
  period : Hy ℝ
  /-- Wall marking from body chart to standard display:
  `(rate*s, rot (spin*s) x)`, future convention throughout. -/
  rate : Hy ℝ
  spin : Hy ℝ
  /-- Rotation and positive time translation of the short screw
  (an approximate compact symmetry). -/
  angle : Hy ℝ
  short : Hy ℝ
  /-- Number of beats per period, integer. -/
  beats : Hy ℝ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
