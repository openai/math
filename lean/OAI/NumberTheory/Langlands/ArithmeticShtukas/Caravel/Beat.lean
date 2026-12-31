module

public import OAI.NumberTheory.Langlands.Lee
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-! # The downwind itinerary -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission PIT Supply Bench Filter
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {p : Course} {x : Years K S} {U : UFrame I}

structure Buoy (p : Course) (x : Years K S) (U : UFrame I) where
  m : S.Records
  skiff : Skiff I Idle
  rate : (p.pier x U m).Rate

structure Reserve (x : Years K S) (U : UFrame I) (r : Thread.Coast x.waters) : Prop where
  inlet : x.Sounding U r
  bank : ∀ᶠ i in U.f, (x.waters i).S.Bank (r i)
  gap : ∀ᶠ i in U.f, (x.waters i).S.Bank (x.portside i \ r i)

/-- Compensation between skiffs, inside a record. -/
def Vac (P : Pier K S) (v w : Skiff I Idle) : Prop :=
  ∀ (a : P.Live v) (b : P.Live w) {r}
    (h : Reserve P.years P.U r),
    Nonempty (a.littoral P.p.c h.inlet ≅ b.littoral P.p.c h.inlet)

namespace Buoy
variable (b : Buoy p x U)
abbrev pier := p.pier x U b.m
abbrev Live := b.pier.Live b.skiff
end Buoy

def Tick (key : x.Buttons) (b c : Buoy p x U) : Prop :=
  b.Live ∧ c.Live ∧
    ∃ m, ∃ (d : b.pier.C ⟶ c.pier.C),
      (bareDepot K p.c).Step U x key p.schedule p.F b.m c.m m d ∧
      (p.pier x U m).Wind ∧
      Vac (p.pier x U m) b.skiff c.skiff ∧
      ∀ X, c.rate (d.obj X) = b.rate X

def Beat (key : x.Buttons) : Buoy p x U → Buoy p x U → Prop :=
  Relation.ReflTransGen (Tick key)

variable {key : x.Buttons} {b c d : Buoy p x U}

theorem Tick.beat (h : Tick key b c) : Beat key b c :=
  Relation.ReflTransGen.single h

theorem Beat.trans (h : Beat key b c) (k : Beat key c d) : Beat key b d :=
  Relation.ReflTransGen.trans h k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
