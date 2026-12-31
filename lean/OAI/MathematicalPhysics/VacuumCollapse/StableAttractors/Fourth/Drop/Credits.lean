module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

/-!
# Restoring couplings (EDrop.1, EAssign.1)

To apply `Sound` equations to dual tests, there will be a fee caused
by modifying the off-diagonal coefficient (removing a CP contribution
to allow propagation in deep sectors).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Ep
variable [Epoch]

/-- Correction to the mixed left hand side for the **local** wave test.
True (`varD`, varying the frozen operator along z) minus modified.
The latter uses a scaled coupler (hence the factor) and is expressed in
RHS signs (hence the plus). -/
def fee [Cur] (z : XState) (C : Coupler .red) (u : TenF) : TenF :=
  varD z.h z.M u + (K.val ^ (0.5 : ℝ)) • fun x => (C.actual x).acc u x

/-- CP accounting property for modified couplers: applied to a test
field with band bound, the fee is a slot plus a small band remainder. -/
structure Credits (z : ℋ XState) (C : ℋ (Coupler .red)) : Prop where
  restore {x i : ℝ} {u : ℋ TenF} :
    eps0 ≤ x → x ≤ 2 → (wedgeV 20).Band root x i u →
    ∃ f : ℋ TenF, Slot 0 (i + 1 + 100*x) f ∧
      (wedgeV 20).Band root x (i - 30*theta) (fee z C u - f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
