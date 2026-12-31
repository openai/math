module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.DeriveFintype

/-! Time directions for the two radiation fields of the tangent experiment. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
/-- Time direction from the central slice. -/
inductive Pol where
  | past
  | future
deriving DecidableEq, Fintype

def Pol.sign : Pol → ℝ
  | .past => -1
  | .future => 1

@[simp] theorem Pol.sign_past : past.sign = -1 := rfl

@[simp] theorem Pol.sign_future : future.sign = 1 := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
