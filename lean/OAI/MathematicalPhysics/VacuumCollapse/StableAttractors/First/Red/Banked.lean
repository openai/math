module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run

/-!
# Bank condition for D
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

attribute [local instance] Run.curr

/-- Macro inputs for analytic estimates of the reduction. The bookkeeping constant
suffices at any standard order. Obtained for the wheel in `WheelAPI`. -/
structure Banked [Run] (a : ℋ Anchor) (c : ℋ Cell) : Prop where
  eq : Ev (a.g = c.g)
  dock (n : ℕ) : Ev (Dock n per a bank)
  room (n : ℕ) : Ev (Room n per c.g bank)
  launch (n : ℕ) : Ev (Gear.Has per n c.β ∧ Gear.Ub n c.β bank)
  gas (n : ℕ) : Ev (Gear.Has per n (bright c) ∧ Gear.Ub n (bright c) bank)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
