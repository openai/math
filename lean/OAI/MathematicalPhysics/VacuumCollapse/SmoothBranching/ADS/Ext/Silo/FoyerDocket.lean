module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible

/-!
# Detailed evidence for the static queries

Here we give the contents of the seal in the quote for a query.
Besides the invoice guarantee, it makes available a full practice:
a vertically licensed and fiscally paid WKB expansion (`Crown`).
This makes it easy for some more advanced uses to look inside the
expansion (e.g., for other comparisons by exact matching).

For concreteness, we give the precise format. In particular a
certain alphabet for bookkeeping is assumed, as are the full
momentum band and a relaxation policy; we don't promise specific
microscopic grammar choices (these are installation details).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Crown

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [D.G.Office]

namespace Bundle

variable [Zoom]

abbrev focus (v : K) : Score.Cases Unit Unit := ((), fun _ => v)

variable (b : Bundle)

/-- Operands for one practice: `Unit` indexing the one spectator. -/
def script : Screenplay b.plan Unit Unit where
  program i k := (b.card (k.2 ())).pen i
  bed k := b.bed (k.2 ())

abbrev alphabet (z : Year) := b.plan.Badge (b.plan.menus (b.meter z).m)

/-- Free parameters of the regime. -/
structure Rig (b : Bundle) (z : Year) where
  terrain : Terrain b.plan Unit Unit
  air : DSL.Ground Unit Unit → Prop
  wA : ℝ
  ether : Lucid.Ether Unit Unit

variable {b} {z : Year}

abbrev Rig.agency (w : Rig b z) : Agency b.plan (b.alphabet z) Unit Unit where
  meter := b.meter z
  stamps := .badge _ _
  D := {n | n.size ≤ b.year.depth}
  Λ := b.Λ
  terrain := w.terrain
  air := w.air
  wA := w.wA
  Ω _ := Plate.fullBand
  ether := w.ether
  relax := true
  frugal _ := ∅
  noPay _ := False

/-- Verification of an installed WKB expansion. For `single` and `pilot`,
the key counts (types) are definitionally equal when the call has its
guest pin literally `true`. -/
structure Practice (w : Rig b z) (u : User w.agency) (G : w.agency.board.Stack) : Prop where
  built : u.Built 0 G
  use : u.Use b.script.plays
  paid (k) : u.WellPaid b.script.plays k
  card (k) : b.script.card w.agency k = b.card (k.2 ())
  tape (k) : (u.tape k).guest = b.visitor
  fast : b.fast.Nonempty → z = b.t'.slip.year
  single (h k) : (u.guest h).single k ≍ D.G.Office.single b.issue 0 0
  pilot (h k θ) : (u.guest h).line.pilot k θ ≍ D.G.Office.pilot b.issue
  credible : b.plan.visits → b.issue.Credible

namespace Practice

variable {w : Rig b z} {u : User w.agency} {G : w.agency.board.Stack}
  (h : Practice w u G)
include h

theorem years (i : b.plan.Leaf) : i.year w.agency.m = i.year b.mile := by
  unfold Plan.Leaf.year
  have ho := i.occupied
  revert ho
  cases i.stand
  · exact h.fast
  · exact fun _ => rfl

theorem stage (k) (i : b.plan.Leaf) :
    w.agency.terrain.stage k i =
      b.stage (b.l (k.2 ())) (b.l' (k.2 ())) i.stand :=
  congrArg (fun c => Card.stage c i) (h.card k)

/-- The screening readout of the practice is exactly the query output. -/
theorem screen (k) :
    Crown.screen b.silent w.agency.m (b.script.card w.agency k) (u.tape k).guest
      (b.script.bed k) =
    (b.E (k.2 ()), b.H (k.2 ())) := by
  rw [h.card, h.tape, screen_years b.silent _ h.years]
  · rfl
  · rfl

/-- And so is the direct WKB reply. -/
theorem reply (k) :
    Crown.reply w.agency.cap (u.score k) (u.ink 0 b.script.plays k) =
      (b.E (k.2 ()), b.H (k.2 ())) :=
  (b.script.screen b.silent .badge u k).symm.trans (h.screen k)

end Practice

/-- The complete seal dossier. -/
structure Dossier (b : Bundle) (z : Year) : Prop where
  practice : ∃ (w : Rig b z) (u : User w.agency), ∃ G, Practice w u G
  ready : ∃ half, b.Ready half
  long : b.plan.visits → (b.meter z).m.Long
  hall : b.t.hall.Link b.t.print.hall
  date : b.t.slip.toAlmanac.Link b.t.print.year
  invoice (v) : Invoice.Answer (b.invoice v) (b.world z) (b.bed v) (b.E v) (b.H v)
  visible (v) : (b.invoice v).Visible (b.world z)
  symm (v x) : (b.E v x).IsSymm

end Bundle

class Foyer.LinenTheory [Foyer.Seal] : Prop where
  key [Zoom] {b : Bundle} {ν e z} : Foyer.Seal.good b ν e z ↔ b.Dossier z

namespace Bundle.Quote

variable [Foyer.Seal] [Foyer.LinenTheory] [Zoom]
  {b : Bundle} {ν : K → K} {e : Spacing K} {z : Year} (q : b.Quote ν e z)
include q

theorem dossier : b.Dossier z :=
  Foyer.LinenTheory.key.mp q.sealed

theorem practice : ∃ (w : Rig b z) (u : User w.agency), ∃ G, Practice w u G :=
  q.dossier.practice

end Bundle.Quote

namespace Foyer

@[instance_reducible]
def makeSeal : Seal where
  good b _ _ z := b.Dossier z

section
attribute [local instance] makeSeal

theorem makeLinenTheory : LinenTheory where
  key := Iff.rfl
end

theorem makeReceiptTheory [Seal] [LinenTheory] : ReceiptTheory where
  invoice q := q.dossier.invoice
  visible q := q.dossier.visible
  symm q := q.dossier.symm

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Foyer.makeSeal
  SmoothBranching.ADS.Ext.Silo.Foyer.makeLinenTheory
  SmoothBranching.ADS.Ext.Silo.Foyer.makeReceiptTheory

end Foyer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
