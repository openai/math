module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderLobby
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic

/-!
# Earlier oracle credentials

For using the earlier effective operators during an era. Alongside
the main operator there's a side operator also including some longer
layers. Here we include the ledger interface for comparing at splices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Silo E.Engine Invoice
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]
  [Geo.Widget] [Relay.Press] [T.Disk.Engine]

def mainCells (lane : Stage.Lane) : Finset Year.Cell :=
  (cells lane .full).filter fun a => a.rank.val < 3 ∧ ¬ Geo.isLip a

def sideCells (lane : Stage.Lane) : Finset Year.Cell :=
  (cells lane .full).filter fun a => (a.rank.val < 3 ∧ ¬ Geo.isLip a) ∨ a.rank.val = 4

section
variable [Zoom]

abbrev stageISO (n : Brochure) (a : Air) : Crown.Stage K :=
  ⟨n.slip.leaflet, n.lobbyISO .full (Sky.turn a) (a 2)⟩

abbrev earlierBill (n : Brochure) (s : Finset Year.Cell) (a : Air) : Invoice.Ledger :=
  Ledger.year n.slip.year (stageISO n a) s 0

abbrev market (Λ : KC) (z : Year) (Ω : Avg.Port) : Score.World :=
  ⟨Λ, Ω, z.x * c 191, z.reserve, z.cap, z.spin⟩

/-- Unit angular aperture. -/
abbrev belt : Avg.Port := {xp | ExactPrice 0 xp.2}

abbrev lowerShelf (y : Slip) : Set K := {x | Fuzzy (2e-20 * y.nextDial.Ldiam) x}

variable [Pen.Press] [Pen.Chief]

structure Decoded (n : Brochure) (o : Oracle) : Prop where
  venue : o.venue = fun a =>
    (Sky.turn a).pull (fun x j k => (n.ledger (a 2)).nom x j k)
  answer {a g} : o.Ready .full a g →
    Answer (earlierBill n (mainCells n.hall.lane) a)
      (market n.hall.lam n.slip.year o.Ω) g (o.serve .full a g) (o.light .full a g)

structure Side (i : G.Issue) (n : Brochure) (o : Oracle)
    (F : Air → MF → MF) (H : Air → MF → OH) : Prop where
  answer {a g} : o.Ready .full a g →
    Answer (earlierBill n (sideCells n.hall.lane) a)
      (market n.hall.lam n.slip.year belt) g (F a g) (H a g)
  symmetry {φ : Rotate.Map} {a b g g'} : Dance i a b φ.iso →
    o.Ready .full a g → o.Ready .full b g' → Rotate.FieldMatch φ Set.univ g g' →
    Rotate.FieldMatch φ Set.univ (F a g) (F b g') ∧
    ∀ c Y, 0 < c → Rotate.PhaseDomain φ Y c belt belt →
      Rotate.PhaseMatch φ Y c 2 (H a g) (H b g')
  symm {a g} : o.Ready .full a g → ∀ x, (F a g x).IsSymm
  width (g : Air → MF) : (∀ a, o.Ready .full a (g a)) →
    UniformZ o.w (Function.uncurry g) →
    UniformZ (i.y.f * c 71) (fun z : Air × K4 => F z.1 (g z.1) z.2) ∧
    let R := fun z : Air × K4 × K4 => H z.1 (g z.1) z.2
    LiftsOn R (Set.univ ×ˢ belt) ∧
    ∀ a xp, xp ∈ belt → Hol R (disc (i.y.f * c 71) (a, xp))
  warm (g : Air → MF) : (∀ a, o.Ready .full a (g a)) →
    UniformZ o.w (Function.uncurry g) →
    let scopes := G.Wx.warmOn i.y (lowerShelf i.y)
    G.Wx.Test i.ann scopes g →
    G.Wx.Test i.ann scopes (fun a => F a (g a)) ∧
    ∀ x, i.h.level x ∈ G.Wx.field i.y ∩ lowerShelf i.y →
    ∀ a t,
      let b := a + Pi.single 1 t
      F a (g a) x = F b (g b) x ∧
      ∀ p, (x, p) ∈ belt → H a (g a) (x, p) = H b (g b) (x, p)

end

open Stage

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
  [Script] [RSky.Lamp] [Cast] [NomNext] [Pen.Press] [Pen.Chief] [Radios]

class Permit : Prop where
  legacy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Legacy nowTicket.filmIssue nextTicket.slip Radios.main
  decoded [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Decoded ahead Radios.main
  side [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Side nowTicket.filmIssue ahead Radios.main Radios.setback Radios.dawn
  healthy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∀ a x, Healthy (fun i j => (Radios.main.venue a x i j).re)
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∀ b i, i ∈ mainCells Scenario.hall.lane → ∀ e, ∃ t,
      Earlier Scenario.hall.ann nowTicket.slip t ∧
      t.Holds (((stageISO ahead b).lobby.stave i).wing e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
