module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Input
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Ramps
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Wave
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

universe u

/-- The packet bound, with finiteness for all packets. -/
def PacketBound {G : QGroup} (a : ℕ) (h : Price G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Packet) ⦃t : ℝ⦄, 0 < t →
    let d := h (t + p.mass) (p.profile G)
    d ≠ ⊥ ∧ d ≠ ⊤ ∧
      d.toReal - t * p.comass - a * ‖p.q‖^2 ∈ Set.Icc 0 (C * p.δ^2)

def Statement : Prop :=
  ∀ ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : QGroup⦄ ⦃B : EvalBase.{u}⦄
    ⦃R : Rotation B G⦄ ⦃h : Price G⦄ ⦃c : Charge G⦄,
    RampLaw tr a → G.Full → R.Trace tr →
    CollisionLaw R h c → ScalingLaw h → PacketBound a h

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
