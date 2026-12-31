module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RobustSingular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Notation for ray convergence

[V] L2. For comparing metrics we prescribe the velocity in
`FieldContrast`. For comparing lower order coefficients with spine
loss, the potentials are irrelevant to principal transport, so for
these purposes may simply be omitted.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave

/-- Metric convergence with spine losses. -/
abbrev MetricContrast (K : Scale) (D : ℋ (Set (X 4)))
    (g : ℋ (X 4 → Mat 4)) (G : X 4 → Mat 4) : Prop :=
  FieldContrast K D (fun x => -(G x).shift) g G

/-- Erase the potential; `L` and `noPot L` have the same principal transports. -/
def noPot {ι : Type} (L : LinearEq ι) : LinearEq ι :=
  fun x => ((L x).p, fun i => i.elim 0 ((L x).low ∘ some))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
