module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Slate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad

/-!
# The Era price dealer requirement on the PG side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply

namespace Wick
open DG
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I}
variable {U : UFrame I} [Serre.Available.{0}]
variable (y : Ketch.Deck E S U) (f : Face)

abbrev crop :=
  (gate y f).comp ((y.lot f).take _)

abbrev world := y.years.scene U f y.recs

def Prime :=
  ∃ (s : ℕ → ℕ) (d : Deck U), y.years.Age U y.buttons s d f y.recs

structure Prepared : Prop where
  padded : ((world y f).gen .direct).Padded (crop y f)
  dense : (world y f).Dense .direct (crop y f)
  bleach : Bleaches y f .direct

end Wick

namespace Atlas

open Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}

variable {c d : Cabin}

abbrev Guest (x : Atlas F B U V) (f) := Wick.W x.old f

abbrev Index {f} (a b : x.Guest f) :=
  (Wick.wick x.old f).edge a b

abbrev edge {f} {a b : x.Guest f} (g : Index a b) : x.Edge a b := g.shoot

/-- A face of the wider picture. -/
abbrev Ledger (x : Atlas F B U V) (f) := Wick.seeds x.old f

abbrev gate (x : Atlas F B U V) (f) := Wick.crop x.old f

namespace Cache
variable (z : Cache k n T)

abbrev hedge (f) (c : Cabin) :=
  (z.raw c).hedge x.valid V f (x.rise c).W₀

abbrev grove (f) (c : Cabin) := (z.hedge f c).grove

variable [Horizon]

structure Patron (f : Face) where
  grown (c : Cabin) (a : x.Guest f) :
    (z.hedge f c).Grown (Point (x.ship n c) (x.onwards a))
  accepts {a b : x.Guest f} {c : Cabin} (_ : Index a b) : DPost n c a b → Prop
  sells (c : Cabin) {a b : x.Guest f} (g : Index a b) :
    ∃ p : DPost n c a b, accepts g p
  written {c : Cabin} {a b : x.Guest f} {g : Index a b} {p : DPost n c a b} :
    accepts g p →
      (z.hedge f c).Legal p.peg ∧ (z.hedge f c).Legal p.num ∧ z.WrittenD (edge g) p

namespace Patron

variable {z} {f : Face} (m : z.Patron f)

/-- Criterion under enamel recore. Need not cover every matching; existence
of matching arrows acceptable by the price dealer suffices.
-/
def Trades (B : Cart.Bridge (ferryD n c) (ferryD n d)) : Prop :=
  ∀ {a b : x.Guest f} {g : Index a b} {p : DPost n c a b},
    m.accepts g p → ∃ q : DPost n d a b,
      m.accepts g q ∧ B.Matched p.peg.mx q.peg.mx ∧ B.Matched p.num.mx q.num.mx

abbrev vertex (c : Cabin) (a : x.Guest f) : (z.grove f c).V := ⟨_, m.grown c a⟩

variable {a b : x.Guest f} {g : Index a b} {p : DPost n c a b}

abbrev peg (h : m.accepts g p) : (z.grove f c).edge (m.vertex c a) (m.vertex c a) :=
  ⟨_,(m.written h).1⟩

abbrev num (h : m.accepts g p) : (z.grove f c).edge (m.vertex c a) (m.vertex c b) :=
  ⟨_,(m.written h).2.1⟩

end Patron
end Cache

namespace Cache

variable (z : Cache k n T) {f : Face} {a b : x.Guest f} {e : Bool}

lemma paid_index (g : Index a b) : PaidEdge (edge g) :=
  g.legal.supports

abbrev SaleA (e : Bool) (a b : x.Guest f) :=
  Ketch.Ticket ((x.finish e).lot f) (fine _ (x.onwards a)) (fine _ (x.onwards b))

abbrev buys (g : Index a b) (s : SaleA e a b) : Prop :=
  ((k e).manifest f).sends (fine _ a) (fine _ b) (Ketch.trivialPeg _ _) g s.peg s.num

abbrev tagA (s : SaleA e a b) : MailA x T e a b :=
  fun j => ParcelNote.echo (z.rack e j) (s.peg j) (s.num.shoot j)

abbrev priceA (s : SaleA e a b) : APost x e a b :=
  issueA (z.tagA s)

lemma writtenA (g : Index a b) (s : SaleA e a b) (hs : buys (k := k) g s) :
    z.WrittenA (edge g) (z.priceA s) :=
  ⟨z.tagA s, ⟨paid_index _,rfl,hs⟩,rfl⟩

variable (h : Ketch.Shifted (x.old.lot f) x.b.base ((x.finish e).lot f))

abbrev onward (a : x.Guest f) : Wick.W (x.finish e) f :=
  ⟨x.onwards a, h.grown (Wick.vertex _ _ a)⟩

abbrev peg (s : SaleA e a b) : (Wick.wick (x.finish e) f).edge (onward h a) (onward h a) :=
  s.den
abbrev num (s : SaleA e a b) : (Wick.wick (x.finish e) f).edge (onward h a) (onward h b) :=
  s.num

lemma priceA_peg (s : SaleA e a b) :
    (z.priceA s).peg = Wick.bend _ _ (peg h s) := rfl

lemma priceA_num (s : SaleA e a b) :
    (z.priceA s).num = Wick.bend _ _ (num h s) := rfl

end Cache
end Atlas

variable [Serre.Available.{0}]

class WickKit : Prop where
  prepared {K : Ac.{0}} [Tensor K] {E : Costumer K} {I : Type} {S : Theme I}
      {U : UFrame I} (y : Ketch.Deck E S U) (f : Face)
      (ready : ∀ i, (y.actor i).Ready) :
    Wick.Prime y f → Wick.Prepared y f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
