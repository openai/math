module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Ticket

/-!
# Schedule at a cup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}

namespace Cup
variable (c : Cup r)

/-- An order supplies a schedule running over the same price ranges,
and generators at the color booth come from plain ones. In addition,
each pin reads the whole color presentation upstairs through an original
dock diagram. -/
structure Order (s : Hall.Schedule c.venue) : Prop where
  runs : s.Runs
  costA : Set.range s.a.price = Set.range (fun i : Zone F => r.a.price i)
  costO : Set.range s.o.price = Set.range (fun i : Zone F => r.o.price i)
  costC : Set.range s.c.price = Set.range c.priceC
  costP : Set.range s.p.price = Set.range c.priceP
  pairedCosts : Set.range (fun i => (s.o.price i,s.p.price i)) =
    Set.range (fun i : Zone F => (r.o.price i,c.priceP i))
  reads (i) : ∃ g : Diag s.Bc.K r.o.D, Nonempty (c.d.comp g ≅ (c.u i).comp s.c.gen)

def Ordered : Prop := ∃ s, c.Order s

end Cup

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
