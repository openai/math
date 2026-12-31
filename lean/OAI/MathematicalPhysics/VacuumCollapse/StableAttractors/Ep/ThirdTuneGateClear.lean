module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Clearance of gates

Near each gate the low pass agrees locally with both
the smoothed uncut metric and the smoothed host.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

open Topology

public theorem gate_clear : Usually (
    ∀ (a : ℋ Addr) (i : ℋ ℤ) (x : ℋ (X 4)), Ev (a ∈ board.gates) →
    (¬ K.Lo 0 (x - ((seat a).x + X.cons (mark i) 0))) →
    EuMacro tuned x ∧
    Ev (g0 =ᶠ[𝓝 x] gHostNiceOn tuned) ∧
    Ev (g0 =ᶠ[𝓝 x] gUNiceOn tuned)) := /-impl-/ by
  generic[4] e =>
    have d := demand% Clearance.desk
    have : Ladder := demand% ladder
    intro a i x ha hx
    have w := Clearance.gate_window d ha i hx
    exact ⟨w.macro_at, w.eq_host, w.eq_uncut⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
