module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerQuery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloInvoiceBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office

/-!
# Invoices from static calls

The recipe is independent of the pricing options. It includes only
the planned packets, with their ink, all known without the bed.
`Bundle.Quote.invoice` certifies that the actual fields conform
to this invoice, in particular permitting comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Crown Invoice

variable [Request] [Design] [Forecast] [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [D.G.Office]

section
variable [Zoom]

def Call.invoice (b : Call) (l l' : Relay.Ledger K) (coat : Coat K KC) : Ledger :=
  Ledger.year b.t'.slip.year (b.stage l l' .ahead) b.fast 0 ++
    (if b.guest then [Entry.guest _ (b.issue.receipt 0 0)] else []) ++
    Ledger.year b.t.slip.year (b.stage l l' .now) b.slow coat

abbrev Bundle.invoice (b : Bundle) (v : K) : Ledger :=
  b.toCall.invoice (b.l v) (b.l' v) (b.coat v)

end

class Foyer.ReceiptTheory [Foyer.Seal] : Prop where
  symm [Zoom] {b : Bundle} {ν e z} : b.Quote ν e z → ∀ v x, (b.E v x).IsSymm
  invoice [Zoom] {b : Bundle} {ν e z} : b.Quote ν e z → ∀ v,
    Answer (b.invoice v) (b.world z) (b.bed v) (b.E v) (b.H v)
  visible [Zoom] {b : Bundle} {ν e z} : b.Quote ν e z → ∀ v,
    (b.invoice v).Visible (b.world z)

namespace Bundle.Quote
export Foyer.ReceiptTheory (invoice visible symm)
end Bundle.Quote

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
