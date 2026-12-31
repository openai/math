module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic

/-!
# Endpoint estimates: definitions

The quantity `gain` incorporates generous costs at the endpoints of a ray,
to state propagation estimates neatly in terms of scalar bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ray
open scoped Matrix.Norms.Elementwise

/-- Endpoint norm-conversion cost at each frequency direction.
Deliberately generous (matrix max norm used everywhere). -/
def penalty (ι : Type) [Fintype ι] (q : WP) (ξ : X 3) : ℝ :=
  (10 + Fintype.card ι + |root q true ξ / len ξ| + |root q false ξ / len ξ| +
    |len ξ / (root q true ξ - root q false ξ)|) ^ 10

variable {ι : Type} [Fintype ι]

/-- Uniform penalty bound at a given time. -/
def Endpoint (L : LinearEq ι) (t c : ℝ) : Prop :=
  ∀ x : X 3, ∀ ξ : X 3, ξ ≠ 0 → penalty ι (L.prin (X.cons t x)) ξ ≤ c

/-- Transport gain including endpoint costs. Only the true sign. -/
def gain [DecidableEq ι] (L : LinearEq ι) (j s t : ℝ) (z : Phase 3) : ℝ :=
  let z' := traj L.prin true s t z
  penalty ι (L.prin (event s z)) z.2 *
    penalty ι (L.prin (event t z')) z'.2 *
    ‖weightedTransport L true j s t z‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
