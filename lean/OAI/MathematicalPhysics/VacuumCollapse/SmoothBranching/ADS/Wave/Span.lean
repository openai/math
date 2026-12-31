module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDraw

/-!
# Spanning from the regular to the rounded station

Estimates used to compare metrics and clocks between the exterior and
regular pumps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

public section

open ZoomCalc Pr Screen

variable [Request] [Design] [Block] [Loom]
variable [Dress] [Draw] [Tidy] [Stamp] [Seat]

/-- Comparison of the regular fill for the rounded solution with
the pump. They use different speeds. We compare on a bounded
time interval, including a band through the wall. -/
class SpanTheory : Prop where
  seat : Price (0.9 * life) (lapse (Draw.reg Dress.z₀) * K.pi - Seat.t)
  gap (x) : x ∈ Stamp.band → |x 0| ≤ 5 →
    Price (life - c 160 * lumen)
      (Stamp.g x - Lab.stamp Dress.speed.ν (Draw.reg Dress.z₀) 0 x)
  d0 : Price (life - c 160 * lumen) (Stamp.d0 - Dress.speed.d0)
  omega : Price (life - c 160 * lumen) (Stamp.ω - Dress.speed.Ω)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
