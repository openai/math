module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Lower dimensional null sets
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set MeasureTheory

/-- Hausdorff measure zero in dimension `d`. No measurable space required. -/
def HNull {X : Type*} [MetricSpace X] (d : ℕ) (s : Set X) : Prop :=
  OuterMeasure.mkMetric (fun r => r ^ d) s = 0

/-- Hausdorff measure zero, in local coordinates, in dimension `d`. In particular
`M.Null n` corresponds to volume zero in charts. -/
def Mfd.Null {n : ℕ} (M : Mfd n) (d : ℕ) (s : Set M) : Prop :=
  ∀ p, HNull d (M.chart p '' (s ∩ (M.chart p).source))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
