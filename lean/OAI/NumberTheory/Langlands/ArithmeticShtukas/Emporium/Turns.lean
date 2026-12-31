module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.EmporiumSale
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

/-!
# Vacant pivot property
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications PIT _root_.CategoryTheory Cart

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable (B : Playbill M D ι)

/-- Playbill plate at an aglet. -/
abbrev board (x : Aglet I) (d : D) (p : Sheet M.N D) :=
  B.stamp.sheet D * (x.root M).sheet d * p

abbrev thru {x y} (f : Edge B.grove.hedge x y) (d : D) (p : Sheet M.N D) :
    B.reader.obj (board B x d p) ⟶ B.reader.obj (board B y d p) :=
  B.reader.map _ _ ((f.shoot.mx.wl B.stamp.batch).wr p.box)

/-- Horizontal pivots are stroke-isomorphisms on live plates. No need for the aglets
to be actual playbill vertices; specializes to the roll stroke when they are. -/
def Turns (lamp : Lamps M) : Prop :=
  ∀ {x y}, Grown B.grove.hedge x → Grown B.grove.hedge y →
  ∀ {f : Edge B.grove.hedge x y}, Vacates f lamp →
  ∀ (d : D) (p : B.edict.Packet),
    B.edict.head.Live (board B x d p.val).tag → B.edict.head.Live (board B y d p.val).tag →
      IsIso (thru B f d p.val)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
