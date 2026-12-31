module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchRun

/-!
# Two chambers, launch sequence stage

This file names the metric arrays that will be used in both the local analysis
and the placement in an exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

/-- The pair of chamber metrics provided by the calibration input. These are the
**physical**, not normalized, coefficients. The chamber-E array `ge` here is before
passage repair; vacuum need not hold on the whole cylinder.

`period` is the spacing between seams (may be a multiple of a station period), `o` a
time margin past the top of chamber E used in preparing the fold.
-/
class Chambers where
  gi : ℕ → V 4 → Mat 4 4
  ge : ℕ → V 4 → Mat 4 4
  period : ℝ
  o : ℝ
  period_pos : 0 < period
  o_pos : 0 < o

/-- Intermediate regularity order. Leaves room above the levels of Am1.1. -/
def Run.seamOrder [Run] : ℕ := Run.r + 10000

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
