module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame

/-!
# The correction planner: interface to static accounts

At the beginning and end of a correction pass we have static
descriptions: a folio of invoices, at each spectator point.
We call the effective density and optical graph obtained there a
`Slip`. This description is independent of the particular
formal solver, grading, and era layout. It *does* depend on
the ledger agreeing literally (including all ink, even on
unsampled lanes) and on the truncation price.

We also supply here the remaining, horizontal, visitor
qualifications, including dilation for the optical peel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

abbrev Parcel.world (p : Parcel) : Score.World where
  Λ := p.Λ
  Ω := zone
  w := p.z.x * c 191
  r := p.z.reserve
  e := p.z.cap
  gain := p.z.spin

namespace Visitor

variable {p : Parcel} (r : Visitor p)

abbrev receipt (v : K) : Score.Receipt (Fin p.guest.keys) where
  pilot := r.pilot v
  seed := (r.single v).play
  allow f := f = (r.single v).play

structure FolioReady : Prop where
  sun (v : K) (c : K) : 0 < c → ExactPrice 0 c →
    Rotate.PilotMatch .ident Set.univ zone c false zone zone (r.pilot v) (r.pilot v)
  lit (v) : (r.pilot v).Lit p.world
  clean (v j) (U : Set K4) : Avg.Wide (p.y.aim j 10) U → U ∩ p.area v ⊆ p.cold v →
    ∀ q, ((r.receipt v).step p.world).RecInv U q p.world.w

end Visitor

namespace Parcel

variable (p : Parcel)

abbrev aheadStage (v : K) := (p.scene .ahead).stage ((), fun _ => v)

abbrev nowStage (v : K) := (p.scene .now).stage ((), fun _ => v)

/-- The static account, with ordinary packets of two years
separated by one guest. -/
def ledger (r : Visitor p) (coat : Stock) (now : Finset Year.Cell) (v : K) :
    Invoice.Ledger :=
  Invoice.Ledger.year p.z (p.aheadStage v) p.ahead 0 ++
  [.guest _ (r.receipt v)] ++
  Invoice.Ledger.year p.y (p.nowStage v) now (coat v)

end Parcel

/-- A static output for the ledger. Just a layer (not assumed to
come with proofs that the ledger and bed are valid), with its
optical frame. -/
def Slip [Pen.Press] [Pen.Chief] (W : Score.World) (l : Invoice.Ledger)
    (g : Prize.BedFn K) (u : Prize K KC) : Prop :=
  ∃ E H, u = Prize.issue g E H ∧
    l.bill.layer W (fun x => (g x).map fun t => (t : KC)) E H ∧
    ∃ w r, Prize.Frame w r g (fun z => (H z).re)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
