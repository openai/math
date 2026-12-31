module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGeo

/-!
# Fine cap for the comparison channel

Used in the interference argument.
For eligible raw solves, preserve cap (physical exponent y, down to
y = a). The conclusion here is on low and harmonic fields — with
a concession near bend events — and outgoing traces. In trace
language: convert any prior safe bound to label cap y − a with the
same cost.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth
variable [Epoch]

abbrev Twist.GateScene (c : ℋ Cell) : Prop :=
  Ev (c.leg = none ∧ ∃ g, c.vertex = .gate g)

/-- Either a gate interaction cell or a regular leg. This allows
the finest-trace argument (cap as low as a). -/
abbrev FineScene (c : ℋ Cell) : Prop :=
  Twist.GateScene c ∨ Ev (∃ p, c.leg = some p ∧ board.Regular p)

/-- Eligible fine plant inputs: at gate interaction cells
only strong slots are loaded. -/
def PumpOnly (c : ℋ Cell) (u : ℋ Feed) : Prop :=
  FineScene c ∧ (Twist.GateScene c →
    ∀ i : ℋ Addr, Ev (i ∈ c.inputs) → Ev (c.strong i = false) → K.TrVanish (u i))

/-- Cap y, with allowance near bends. -/
def PlantCap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℋ Cell) (y : ℝ) (v : ℋ (X 4 → E)) : Prop :=
  (Cell.view c).Cap (max y (2 * a)) v ∧
  ((Cell.view c).restrict OffBend).Cap y v

structure PlantCapLaw (c : ℋ Cell) (y : ℝ) (v : ℋ Entry) : Prop where
  low : PlantCap c y v.low
  harm (p : ℋ Port) (n : ℋ ℤ) (h : Ev (Far.Charge.harm p n ∈ carrier.charges)) :
    PlantCap c y (v (.harm p n))
  give {i : ℋ Addr} (hi : Ev (i ∈ c.slots)) {d b : ℝ} :
    Safe d b (c.give v i) → Safe (y - a) b (c.give v i)

class PlantTwist : Prop where
  raw {c : ℋ Cell} (hc : Ev c.Ok) {y : ℝ} (hy : a ≤ y ∧ y ≤ 0.051)
      {f : ℋ LF} (hf : LFGood y 1.001 f)
      {u : ℋ Feed} (hu : Cell.disk c y u) (hp : PumpOnly c u) :
    PlantCapLaw c y (c.raw f u)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
