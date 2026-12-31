module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic

/-!
# Provenance of a receipt profile by linear propagation

See `PriceCells.leg`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K Cell)

/-- The profile at this receiving socket is obtained by passing
an input through the preceding long leg on the fundamental.
Recovered input cost incorporates leg gain; allows 1000 loss in
comparison to a specified cost at receipt. Quantified to allow direct
use with the gate and slot consuming the socket.

This is useful e.g. to infer constraint suppression. -/
def Provenance [Epoch] (s : ℋ Socket) (f : ℋ LF) (i : ℋ ℤ) (cost : ℝ) (u : ℋ Profile) : Prop :=
  ∀ {g : ℋ Gate}, OnBoard g → ∀ {a : ℋ Addr}, Ev (a ∈ g.ins) → Ev (g.consumes a = s) →
    let c : ℋ Cell := (Cell.gate g i).prev a
    2.02 * Ep.b ≤ Cell.duration c ∧
    ∃ v : ℋ Profile,
      K.Rapid (0.051 - Ep.a) (cost + Cell.duration c - 1000) v ∧
      K.Similar (c.pass f ((Cell.gate g i).prevSlot a) 1 v) u

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
