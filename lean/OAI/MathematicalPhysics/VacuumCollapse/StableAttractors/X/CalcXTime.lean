module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-! Splitting time translation on an event. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X

set_option autoImplicit false

public lemma cons_add_time {d : ℕ} (t s : ℝ) (x : X d) :
    cons (t+s) x = cons t x + cons s 0 := by
  rw [← cons_add, add_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X
