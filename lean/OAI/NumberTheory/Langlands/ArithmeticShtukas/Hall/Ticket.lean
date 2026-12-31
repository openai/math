module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Track

/-!
# Tickets and schedules

To execute a Bridgeland lift on a stage (`Carousel`), we'll want
a `Schedule` on the source venue, supplying seals there. `Accepts`
is the close-prices and display condition on a family of passports
across which to do the lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

open LatticeModifications

structure Ticket (B : SealBase) (X : DGCat.{0}) where
  [stable : Stable X]
  gen : Diag B.K X
  test : Enh X B.T
  price : B.I → Price X.triCat

namespace Ticket

variable {B : SealBase} {X : DGCat.{0}}

abbrev «seal» (t : Ticket B X) : Seal B :=
  @Seal.mk B X t.stable t.gen t.test t.price

def of (s : Seal B) : Ticket B s.S := ⟨s.gen,s.test,s.price⟩

lemma seal_of (s : Seal B) : (of s).seal = s := rfl

end Ticket

variable {I : Type} {V W Z : Venue I}

structure Schedule (V : Venue I) where
  mode : Seal.Mode
  Ba : SealBase
  Bc : SealBase
  Bp : SealBase
  a : Ticket Ba V.A
  o : Ticket Bp V.O
  c : Ticket Bc V.C
  p : Ticket Bp V.P

namespace Schedule

variable (s : Schedule V)

structure Runs : Prop where
  plain : Carousel.Track s.a.seal s.mode
  color : Carousel.Track s.c.seal .full
  pin : Upgrade s.o.seal s.p.seal V.d
  covers : Covers s.a.seal s.c.seal V.j
  seeds (i) : ∃ z, Nonempty (V.j.ob z ≅ s.c.gen.ob i)

structure Accepts [Stable W.C] [Stable W.P]
    (ac : Set (Price W.C.triCat)) (ae : Set (Price W.P.triCat))
    {r : Type} (L : r → Passport V W) : Prop where
  finish : Finish ac
  pool : Pool ae
  displays (i) : Displays ac ae (W.u i)
  price : ClosePack s.c.seal ac (fun q => (L q).c)
  pinPrice : ClosePack s.p.seal ae (fun q => (L q).p)

end Schedule
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
