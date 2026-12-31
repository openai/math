module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstCoal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.SealDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorNominal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorSlots

/-!
# CP response choice and seal comparison

We respond to a CP input by a tiny outgoing letter and a damped
contribution. The outgoing letter is compatible with playing also
in outer (slow and ribbon) equations. A plot plays the pulses,
starting from the nominal letter, scaling that letter,
and adding this response.

Differentiating the summed flashes supplies the CP input and also
the *shot*, up to a new smaller CP force and high-order errors. This
is the seal calculation (see PLine). We only need first variations
for the seal: through mixed order flare variations are
still CP, allowing a larger size (see Coal).

Main result `strike` in `Strike`. CP force at given price (`Slot`) bundles
exponential growth weight with damping (through the end time
`freeze`, then zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false

public section
noncomputable section

open Packet ER Fourth.I Function Filter Topology

@[expose] section
variable [Epoch]

/-- Response messages and direct terms, per birth. -/
structure Reply where
  letter : BID → CMsg
  extra : BID → CLight

/-- CP input price. The budget at time t is exp(γ t) times K to this power
(`slotWeight`), besides depth factors and damping (see `CP`). -/
def toll : ℝ := -Epoch.tiny 49_000_000

/-- A suitably small outgoing response. -/
structure Sends (γ : ℋ ℝ) (r : ℋ Reply) : Prop where
  letter {i : ℋ BID} : Born i →
    Stitch.Put (birth i).parcel (r.letter i) (slotWeight γ (toll / 2) (birth i).slot)
  extra {i : ℋ BID} : Born i →
    CPAt (birth i) (Source.m rates) (fun t => Real.exp (γ * t)) (r.extra i)

section
variable [Cur] (s : Coal) (j : Fin 2)

/-- Early footprint (also add the amp variation to the scalar part). -/
def memory (i : BID) (c : ℝ) : FVec :=
  let t := (birth i).early
  Line.Face.motion (hearth.slots t)
    (pd j (fun q => (s.stage q).slots t) 0)
    (c + pd j (fun q => (s.stage q).amp t) 0)

end

/-- Compatibility with state and reply, on plot axis j.

Here sample agreement and auxiliary agreement are exact. Early memory
is only tested within some tolerance.
-/
structure Match (γ : ℋ ℝ) (r : ℋ Reply) (u : ℋ XState)
    (j : Fin 2) (i : ℋ BID) (s : ℋ Coal) (c : ℋ ℝ) : Prop where
  scalar : K.g.Dom c (charge γ (birth i).slot)
  send : Ev (∀ z : ℝ, s.msg (Pi.single j z) =
      letter i + z • (c • letter i + r.letter i) ∧
    s.extra (Pi.single j z) = z • r.extra i)
  sample : Ev (∀ t ∈ (birth i).flight,
    Set.EqOn u.h (fun x => pd j (fun q => (s.stage q).g x) 0) (readSamples t))
  aux : Ev (∀ z : ℝ, ∀ x : X 4, x 0 ∈ (birth i).flight →
    let fr := (s.stage (Pi.single j z)).fr
    fr.a x = hearth.fr.a x + z • scaleAux u.M x ∧
    fr.f x = hearth.fr.f x ∧ fr.lam x = hearth.fr.lam x)
  memory : K.g.Dom (s.memory j i c - u.F i.1)
    (slotWeight γ (-10 * p) (birth i).slot)

/-- Reply certificate for input CP forcing v. The choice of reply is independent
of the plot; if it matches, the flash variation minus shot recovers v through
a cheaper CP residual and a very high accuracy band error. -/
structure Answers (γ : ℋ ℝ) (v : ℋ TenF) (r : ℋ Reply) : Prop
    extends Sends γ r where
  strike {u : ℋ XState} (j : Fin 2) {R : ℋ ℝ} {f : ℋ (BID → Coal)} :
    (wedS 20 γ).Cap 2 u → Basket γ R f →
    (∀ i : ℋ BID, Born i → ∃ c : ℋ ℝ, Match γ r u j i (f i) c) →
    ∃ residual : ℋ TenF, Slot γ (2 * toll) residual ∧
      (globalV γ).Band (root + 500) (2 * p) (-500 * theta)
        (record [j] (flare f) - v - shot u - residual)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
