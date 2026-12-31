module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Proper
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KerrHorizonAPI

/-!
# Consequences of optical access

Weak access from near Scri is unconditional.
If the early edge escapes everywhere, the late retained region
stays outside the auxiliary horizon, thus away from the wall
and still seeing Scri (before deletion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false

open SmoothBranching

open Set Filter

public structure Deck.Outside {S : Scene} (D : Deck S) (d : Backdrop) : Prop where
  away : D.Away S.R
  escapes (y) : y ∈ S.R ∩ S.L → ∃ z ∈ S.scri ∩ S.L, S.h.Chron S.L y z
  gap (y) : y ∈ S.D ∩ S.L → 0 < d.h.gap (D.c y)

public class ReachAPI : Prop where
  reach : ∀ᶠ d in Backdrop.general, ∀ {S} {D : Deck S}, D.Ok → D.m = d.cyl.g →
    D.Access ∧ ((∀ n, rad n = 1 → D.f n < d.h (0, n)) → D.Outside d)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
