module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastStation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Literal dual of the expanding station

For a fixed reference point we need the microlocal estimates
for both the forward return and its transpose. In particular this
provides the dual hypothesis in `Trim.Backed`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha

abbrev Return.opposite {I : Type} [Fintype I] [DecidableEq I]
    (x : Return I) (d : Shop) : Return I :=
  ⟨x.m.dual, d, x.P, x.β⟩

namespace East
open SmoothBranching

/-- Complementary shop for the literal dual of the expanding station. -/
def opp : Shop where
  out := ball (rflip 0.130)
  inner _ := ∅
  st := ballStencil

class FacingAPI : Prop where
  facing : shop.BackToBack opp
  dual_frozen {θ γ P k s u} (h : Base θ γ P k s u)
      {β : ℝ} (lo : -0.1 ≤ β) :
    ((ret γ P β s u).opposite opp).Frozen (k - 100 : ℝ)

export FacingAPI (facing)

namespace Base

export FacingAPI (dual_frozen)
end Base

end East

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
