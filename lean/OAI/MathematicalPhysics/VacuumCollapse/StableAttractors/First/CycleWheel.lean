module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleLast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleBundle

-- internal

/-!
# Cycle data

Our macro family (V C8). We pick a candidate via epsilon with an internal
specification. Both names depend on Cut and
Trial; the last two parameters (bookkeeping constant, period) are irrelevant
for `well`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

-- begin internal

namespace Cycle

/- Keeping these definitions light — using an abstract specification
rather than the actual construction — allows compiling data-using
chapters in parallel with the long proof of `wheel_bundle`. They all
live at a fixed Trial prefix (independent of the last two arguments
by definitional equality). -/

private def Great [Cut] [Trial] (w : (ℕ → X 4 → Cell) × ℝ) : Prop :=
  ∀ b p : ℋ ℕ, Large b → Large p →
    Bundle (last b p) (w.1 p) depth w.2

private def chosen [Cut] [Trial] := Classical.epsilon Great

end Cycle

-- end internal

/-- The family of slow effectively solving cycles (on `cube`). -/
public def wheel [Cut] [Trial] : X 4 → Cell := /-impl-/
  Cycle.chosen.1 Trial.p

/-- Final cap threshold (argument for `Red.cone`). -/
public def well [Cut] [Trial] : ℝ := /-impl-/
  Cycle.chosen.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
