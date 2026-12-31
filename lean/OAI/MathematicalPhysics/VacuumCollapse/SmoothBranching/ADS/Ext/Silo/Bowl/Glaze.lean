module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Compact iteration: checkpoint equation

An accuracy predicate at real scale, for the year specified by the
calendar, and its zoom counterparts (the seam for both consuming
and producing this accuracy). These should use the *single*-year
solver at the bed, including the year's coat according to the
geography of this year, and the plate at the checkpoint.

The predicate is required off varying cut regions, as reported by
`reach`: high values here indicate we are in such a region, where we
won't initially demand the price for a particular rank; the passes
will successively fix this.

This is a common checkpoint rule. Doesn't preclude additional rules,
e.g. tighter accuracy on special sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- Raw effective fields at checkpoint; the bus argument is
the state. Like the real accessor for the coat or bed, this is
a fixed function *before* any schedule is carried out. -/
class Glaze [Request] [Design] [Forecast] [Block] where
  read : Stage.Input → Bus → Prize ℝ ℂ

variable [Request] [Design] [Forecast]

/-- Real-size cutoff. -/
def bar (a : Almanac ℝ) (j : Year.Rank) : ℝ :=
  let unitYear : Year := ⟨a.page, 1, zero_lt_one⟩
  a.X ^ (-(54.5 * unitYear.p j))

/-- Real accuracy test. Only need test on a time strip because
of periodicity. -/
def Check (a : Almanac ℝ) (h : Hall ℝ) (reach : ℤ → (Fin 4 → ℝ) → ℝ)
    (u : Prize ℝ ℂ) (goal : Plate.Fn ℝ) : Prop :=
  ∀ (j : Year.Rank) (x : Fin 4 → ℝ), 2 ≤ Hall.radius x → Hall.radius x ≤ 4 →
    |x 0| ≤ 8 / a.time.inherited →
    h.Scan a.X 0 x → reach ((j.val : ℤ) - 1) x ≤ 0.975 →
    u.Test h (h.coneWidth a.X 0) (bar a j) goal x

variable [Zoom]

/-- Accuracy on entrance. Margins include small losses in passing
from real-scale tests. -/
def Entry (a : Slip) (h : Hall K) (reach : ℤ → (Fin 4 → K) → K)
    (r : Prize K KC) (p : Plate K) : Prop :=
  ∀ (j : Year.Rank) x, h.Scan a.X 0.005 x → reach ((j.val : ℤ) - 1) x ≤ 0.972 →
    r.Fits h (h.coneWidth a.X 0.005) (54.49 * a.year.p j) p x

/-- Requested accuracy on exit, in preparation for returning
to real scale. Here `a` will be the *next* slip. -/
def Tuck (a : Slip) (h : Hall K) (reach : ℤ → (Fin 4 → K) → K)
    (r : Prize K KC) (p : Plate K) : Prop :=
  ∀ (j : Year.Rank) x, h.Scan a.X (-0.01) x → reach ((j.val : ℤ) - 1) x ≤ 0.976 →
    r.Fits h (h.coneWidth a.X (-0.01)) (54.6 * a.year.p j) p x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl
