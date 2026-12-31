module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Route
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.Sol
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck.Sight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectScenario
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePayoff
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Experiment

/-!
# Family interface: a team of spacetimes

Together for trap exclusion near birth and for the measurement laws. A single
team concerns a single background: thresholds needn't vary continuously
between backgrounds here, and we don't ask that any manifolds or markings
vary continuously. All essential uniformity for varying the pulse in this
interface comes from:

* an exactly fixed hearth and beacon;
* through pulse insertion, control in the coordinates of a `Ferry`;
* estimates and continuity on the deck.

`Team.OK` is a set of hypotheses independent of smallness regimes the user
needs. Users can add arbitrary eventual backdrop conditions by hypothesis `On`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false
open Set
noncomputable section

open SmoothBranching

/-- One member of the team; the two type parameters are exactly the shared
early data. -/
structure Case (a : Hearth) (beacon : Law.Beacon) where
  b : Pulse.Ferry
  d : Backdrop
  f : News
  s : Setup a beacon b
  p : Place s.scene.N
  σ : V 3 → p.M

namespace Case
variable {a : Hearth} {beacon : Law.Beacon} (c : Case a beacon)

abbrev scene := c.s.scene
abbrev deck := c.s.deck c.d.cyl.g
def sol := c.deck.sol c.p c.σ

structure OK (x B C : ℝ) : Prop where
  ready : c.s.Ready c.f c.d.cyl.g
  restored : c.scene.Restored c.p c.f
  proper : c.deck.Proper c.p
  phase : c.d.Phase c.b.f x B C
  sight : c.deck.Sight c.p c.d x C
  all_visible : x ≤ B → ∀ q ∈ c.scene.R, ∃ r ∈ c.scene.D ∩ c.scene.scri,
    c.scene.h.Chron c.scene.D q r

end Case

structure Team where
  a : Hearth
  beacon : Law.Beacon
  w : Law.Payoff
  run : Optics.Run
  plan : Optics.Scenario
  l : ℝ
  disk : Set (V 3)
  get : ℝ × V 3 → Case a beacon

namespace Team
variable (t : Team)

def dom := Ioo t.l 1 ×ˢ t.disk

def exp : Experiment where
  sol z := (t.get z).sol
  B := t.plan.B
  C := t.plan.C

def On (extra : Set Backdrop) : Prop :=
  ∀ z ∈ t.dom, (t.get z).d ∈ extra

structure OK : Prop where
  hearth : t.a.Valid
  zero : t.a.c.lam = 0
  cert : ∃ k ≥ 100, CoreOut.Cert k t.a.c
  success : t.w.Success t.a.c
  beacon : t.beacon.Valuable t.a.c t.w.ρ
  disk : IsOpen t.disk ∧ t.disk.Nonempty
  shape : t.run.Reg
  box : t.dom ⊆ Optics.box 3
  scenario : t.plan.Valid t.run t.l t.disk
  birth (y) : y ∈ t.disk →
    t.a.b.addr t.a.f.G (t.plan.birthAddress t.run y) ∈ t.w.safe
  cloak (y) : y ∈ t.disk →
    t.a.b.addr t.a.f.G (t.plan.address t.run y) ∈ t.w.safe
  backs : (fun z => (t.get z).d) = t.plan.d
  route : Route t.a t.plan.d t.l t.disk (fun z => (t.get z).f)
    t.run.toPatterns (fun z => (t.get z).b)
  each (z) : z ∈ t.dom → (t.get z).OK z.1 (t.plan.B z.2) (t.plan.C z.2)

end Team

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
