module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TokenMake

/-!
# Hardware supplying the printing beams

Every beam gets its own final gate and token sources. Gain lines alternate a
quartet forward and reversed (the same used at the final gate). Thus along
the gain relays going into the first-row signal leaf, each relay output
and next input agree on label geometry; the first label coordinate is a
common address, and modulation directions along the chain come from the
same screen geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
open Fifth.Send

variable [Epoch]

/-- Relay config, with `n` more hops after this one. -/
def senderRelay : ℋ (ℕ → Relay.Config) := fun n => {
  P := if n % 2 = 0 then quartet.reverse else quartet
  τ := finalScreen
  tx := ⟨Mat.one 3, 0, Mat.one 2⟩
}

/-- Supplier at a final-gate slot (all except the controller drive). -/
def senderToken : ℋ (Fibre → Addr → Token) := fun i j => {
  region := (i.root.child false).child j
  out := finalSocket i j
  cfg := senderRelay
}

/-- One block in the sender layout. -/
def fibreBlock : ℋ (Fibre → Layout) :=
  fun i => (∑ j ∈ i.slots, (senderToken i j).layout) + {finalGate i}

/-- Builder of the sender layout. -/
def senderBuild : ℋ Layout := ∑ i ∈ fibres, fibreBlock i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
