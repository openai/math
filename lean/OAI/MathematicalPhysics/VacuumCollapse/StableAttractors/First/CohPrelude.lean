module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionWheelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.Solid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Gas

-- internal

/-!
# Background bounds for wheel
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

attribute [local instance] Run.curr

variable [Cut] [Run] {u : ℋ (X 4)}

public lemma wheel_background (hu : Ev (u ∈ cube)) :
    Roll.Background (wheel u) := /-impl-/
  Roll.background (bank_wheel hu) (feel_wheel hu).1 (feel_wheel hu).2

public lemma wheel_stress (hu : Ev (u ∈ cube)) {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) :
    N.g.Sym ⊤ (wheel u).S x (fun _ => (len x)⁻¹) 1 := /-impl-/ by
  have hb : N.g.Dom bank 1 := by simpa using (N_bank_fun id).dom
  refine .of_fin fun n _ => ?_
  have hn := (bound_wheel hu (n+3)).mono fun h => h.2.2.2.2.2
  exact (Red.Sheath.solid_of_ub (by push_cast; linarith only) hn x hx).mono hb

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
