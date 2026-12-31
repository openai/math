module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Slow messages with many vanishing moments

Input estimates used to reserve a longitudinal buffer at the
start of the uncut construction (Thread, EClip.3). Coordinates
are comoving triples (z, y), unshifted. This `LeanMail` condition
is used in making the slow parcels and decomposing the messages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

/--
Bounds on slow message data in the uncut problem.

Intended to apply to the **primitive** profile used as input to
the cusp expansion. Arbitrarily high further primitives in z
(any fixed standard order) are to be available. They have subpower-cost
derivatives and subpower support (also separated from y=0 on
the inverse-subpower scale).
-/
def LeanMail (f : ℋ (X 3 → X 2)) : Prop :=
  ∀ j : ℕ, ∃ g : ℋ (X 3 → X 2), ∃ r : ℋ ℝ,
    Ev (pds (List.replicate j (0 : Fin 3)) g = f) ∧
    (∀ x : ℋ (X 3), Ep.K.g.Sym ⊤ g x 1 1) ∧
    Ep.K.Bd 0 r ∧
    Ev (1 ≤ r ∧ ∀ x, g x ≠ 0 → ‖x‖ ≤ r ∧ r⁻¹ ≤ ‖X.tail x‖)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
