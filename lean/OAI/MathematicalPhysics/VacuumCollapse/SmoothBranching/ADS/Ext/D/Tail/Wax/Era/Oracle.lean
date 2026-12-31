module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Views
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerQuery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Lobby

/-!
# Interface for waxing

The inputs we need from full and thin palettes.

* `Base`: Meeting basic criteria to work on the extension (including
  when going to a thin palette).
* `Oracle`: Sharp-width equations for the sweep itself. These are
  computed using a trim, *not* claimed for unrestricted solves. The
  criterion that anchors us for comparison is an invoice: an
  accompanying thin-palette solve giving an answer (in a localized
  aperture), plus two grades of comparison with the trim.

The second interface will let us keep sharp angular widths, exact
even at fine resolution in depth, needed in sweeps of depth corridors
with extraordinarily high price endpoints. In addition to the
angular-width results for equations, we also require that the oracle
supply optical data. We don't require the same angular widths of
that data — we just want sharp prices, symmetries, and enough
regularity for later rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Office]
variable [Zoom] (e : Era)

/-! ## Invoices -/

abbrev issue := e.ticket.filmIssue
abbrev stage (v : K) : Crown.Stage K :=
  ⟨e.y.leaflet, e.ticket.lobby (e.ledger v) .full⟩

abbrev panel (v : K) (a : Year.Cell) : Invoice.Panel :=
  ⟨e.y.year, a, e.stage v, e.coat v a⟩

abbrev pens (s : Finset Year.Cell) (v : K) : Invoice.Ledger :=
  Invoice.Ledger.cells s fun a _ => .pen (e.panel v a)

abbrev guest : Invoice.Entry := .guest _ (e.issue.receipt 0 0)

abbrev keepLedger (v : K) : Invoice.Ledger := e.guest :: e.pens e.retained v
abbrev fullLedger (v : K) : Invoice.Ledger := e.guest :: e.pens e.active v

abbrev world := Bundle.rateWorld e.lam e.z.year

/-- World with aperture over J; other fields unchanged. -/
abbrev focus := e.world.loc e.J e.world.e

/-! ## Annual calls -/

abbrev royal (h : K → Cloth K) : Bundle :=
  ⟨.one e.ticket, e.ledger, e.ledger, e.lam, e.coat, h⟩

abbrev stale : Bundle :=
  ⟨.plain e.ticket, e.ledger, e.ledger, e.lam, e.coat, e.g⟩

abbrev prize [D.G.Maker] (h : K → Cloth K) : Vach := (e.royal h).prize
abbrev plain [D.G.Maker] : Vach := e.stale.prize

/-! ## Starting criteria -/

abbrev staff := Pen.Print.staff e.y.page
abbrev stave (v : K) (a : Year.Cell) := e.b.stave .full a v

/-- Exterior region invariance and transaction silence on actual samples. -/
structure PenLive : Prop where
  room : Scope.Room (Scope.width e.y) e.V
  safe (v a) : a ∈ e.retained → Rotate.TrailSafe (e.stave v a) e.V
  txn (v a) (ha : a ∈ e.retained) (l : e.staff.Lane) (i b) :
    e.staff.solo l = false →
    let s := e.stave v a
    ∀ z ∈ Rotate.offsets s,
      ∀ x ∈ Rotate.Samples (e.y.year.pen a 20000) (Rotate.offsets s) e.V (s.wing i),
        e.coat v a l i b (z, x) = 0
  move {x y} : G.Office.move e.issue x y → x ∈ e.V → y ∈ e.V

structure Base [D.G.Maker] [Relay.Loom] : Prop where
  anchor : e.Anchor
  fake : e.fake ≤ 6
  flat (x) : 6 ≤ Hall.radius x → e.venue x = keta 4
  tender : e.Tender e.plain e.reach
  live : e.PenLive
  stale : e.stale.Ready false
  ready {h} : e.Skin h → (e.royal h).Ready false

/-! ## Requested regularity -/

structure Froth (F : K → Cloth K) : Prop where
  warm : e.Warm e.J F
  time (v x) : x ∈ e.J →
    ∀ s t, Round e.y.time.inherited e.y.time.slow s t →
    F (v + s) (AxK.shiftT t x) = F v x
  lifts : LiftsOn (Function.uncurry F) (Set.univ ×ˢ e.J)
  symm (v x) : x ∈ e.J → (F v x).IsSymm

def opWidth := if e.pb then e.y.x * c 93 else e.y.x * c 78

structure Mist (H : K → Plate.FullFn K) : Prop where
  hol (v) (z) : z ∈ e.Ω → Hol (Function.uncurry H) (disc e.opWidth (v, z))
  lifts : LiftsOn (Function.uncurry H) (Set.univ ×ˢ e.Ω)
  time (v z) : z ∈ e.Ω → ∀ s t, Round e.y.time.inherited e.y.time.slow s t →
    H (v + s) (AxK.shiftT t z.1, z.2) = H v z
  axial (v z) : z ∈ e.Ω → ∀ t,
    H v (AxK.rot t z.1, AxK.rotM t *ᵥ z.2) = H v z

/-! ## Requested output -/

abbrev p0 := e.y.year.p 0
abbrev topRate := e.y.year.P 31

structure Trim (h F : K → Cloth K) (H : K → Plate.FullFn K) (v : K)
    (f : MF) (G : OH) : Prop where
  answer : Invoice.Answer (e.keepLedger v) e.focus (Call.tint (h v)) f G
  density (x) : x ∈ e.J → Price (58 * e.p0) (F v x - (f x).map KC.re)
  ham (z) : z ∈ e.Ω → Price (58 * e.p0) (H v z - (G z).re)
  exact_f (x) : x ∈ e.J → x ∈ e.V → F v x = (f x).map KC.re
  exact_h (z) : z ∈ e.Ω → z.1 ∈ e.V → H v z = (G z).re

def Oracle : Prop :=
  ∀ h, e.Skin h → ∃ F H, e.Froth F ∧ e.Mist H ∧ ∀ v, ∃ f G, e.Trim h F H v f G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
