module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Pace

/-!
# Paid lifts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {z' : Galley.Bow x} {w' : Galley.Bow y}
variable {F' : Face} {L' : Layout S} {r' : Derby z' w' F' L'}
  {c : Cup r} {c' : Cup r'} {f : Leg r.pier r'.pier} {k : ℝ}

def Funded (f : Leg r.pier r'.pier) (k : ℝ) : Prop :=
  ∀ i : Zone F, ∃ j : Zone F', Pace (r.o.price i) (r'.o.price j) k f.o

/-- Whenever the leg pays on the original pin, the lift pays on color and pin. -/
def Paid (f : Leg r.pier r'.pier) (k : ℝ) (v : Lift c.venue c'.venue) : Prop :=
  ∀ (i : Zone F) (j : Zone F'),
    Pace (r.o.price i) (r'.o.price j) k f.o →
    Pace (c.priceC i) (c'.priceC j) k v.c ∧ Pace (c.priceP i) (c'.priceP j) k v.p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
