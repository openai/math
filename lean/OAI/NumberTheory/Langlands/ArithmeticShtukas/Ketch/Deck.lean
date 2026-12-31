module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mast
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Spine.Wind

/-!
# Framed Actors and helices between them
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory DG LatticeModifications Emission PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}

variable {E : Costumer K} {S : Theme I} {T : Theme J} {R : Theme L}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}

structure Deck (E : Costumer K) (S : Theme I) (_U : UFrame I) where
  actor : Costume.Yearly E S
  view : ∀ i, (actor i).View
  recs : S.Records

namespace Deck

variable (x : Deck E S U)

abbrev years := x.actor.years x.view
abbrev buttons := x.actor.buttons x.view
abbrev tray (i : I) := (x.recs i).tray

variable [Serre.Available.{0}]

abbrev lot (F : Supply.Face) := x.years.lot U F x.recs
abbrev venue (σ : Seal.Mode) (F : Supply.Face) := x.years.venue U σ F x.recs
abbrev key (σ : Seal.Mode) (F : Supply.Face) := (x.years.screen U F x.recs).key σ

end Deck

abbrev Deck.port (x : Deck E S U) (i : I) :=
  ((x.actor i).a.port (x.view i)).pull (x.actor i).wire

abbrev Deck.sys (x : Deck E S U) (i : I) := (x.port i).sys

structure Helix (x : Deck E S U) (_b : U.Branch V) (y : Deck E T V) where
  twist (i : I) : (x.sys i).Junction y.sys

variable {x : Deck E S U} {y : Deck E T V} {z : Deck E R W}
variable {b : U.Branch V} {b' : V.Branch W}

namespace Helix

variable (f : Helix x b y) (g : Helix y b' z)

structure Valid : Prop where
  blow : ∀ᶠ i in U.f, (f.twist i).Valid (b.over i)
  trays : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, x.tray i = y.tray j

def trans : Helix x (b.trans b') z where
  twist i := (f.twist i).branch (b'.intoAfter (b.over i)) g.twist

variable {f g}

theorem Valid.trans (hf : f.Valid) (hg : g.Valid) : (f.trans g).Valid where
  blow := by
    filter_upwards [hf.blow, b.eventually_iff.mp hg.blow] with i hi h using
      hi.branch (b'.intoAfter (b.over i)) h
  trays := by
    filter_upwards [hf.trays, b.eventually_iff.mp hg.trays] with i hi h
    exact (b'.intoAfter (b.over i)).eventually_iff.mpr ((hi.and h).mono
      fun j hj => hj.2.mono fun _ => Eq.trans hj.1)

end Helix

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
