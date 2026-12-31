module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.District.PaintDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit

/-!
# Nominality on all unary visible palette faces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {L : Ac.{0}} [Tensor L]
variable {g : Config F}
variable [Serre.Available.{0}]

namespace Gov

variable {I W : Type}

/-- Era nominality. The horizon is viewed at a station over an eligible (possibly
multi-slot) campaign. Only the visible colors must lie on one slot; these include
a star. `Paints` only constrains values on this visible palette; the price matrix
takes length columns at these limiting colors. -/
structure Radiant (H : Gov g W L) (D : Depot L) (U : UFrame I) (d : District g W I) :
    Prop where
  hasPaint : d.HasPaint U
  nominal {x} {e : Deck U} {m} {i} {p : Palette g.clock U} {col} :
    d.Eligible U x → e.Under x.shape → (H.bureau.patch d x).OK e m →
    d.Pal i p → Ramp.LE U.f p.toRamp x → e.Covers p.shape →
    Paints U d.r p.toRamp col →
    (D.Venue U (H.years I) p.shape m).P.Nominal (StarPower.polar col p.shape)

end Gov

end OAI.NumberTheory.Langlands.ArithmeticShtukas
