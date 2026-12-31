module

public import OAI.NumberTheory.Langlands.Stock.Fuse.FusePull

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# Shelf transitions

Units and active stock fences for sensors. A `Gate` is just a fuse over
a passive wire functor. `Sync` exhibits common coefficients realizing
two tuples (acting on all wires).
-/

open scoped Ac
variable {A B : Ac.{0}} [Tensor A] [Tensor B] {S T : Store.{0}}

abbrev Shelf (W : Stock A S) := W.arr (tUnit A) (tUnit A)

/-- The action of a shelf entry alongside a passive wire. -/
def action (W : Stock A S) (f : Shelf W) (X : A) : W.arr X X :=
  W.F.map (tLUnit X).inv ≫ₐ W.A.wr f X ≫ₐ W.F.map (tLUnit X).hom

structure Gate (W : Stock A S) (V : Stock B T) where
  j : TFun A B
  fuse : W.Fuse (V.pull j)

namespace Gate

variable {W : Stock A S} {V : Stock B T} (g : Gate W V)

abbrev map {X Y : A} (f : W.arr X Y) : V.arr (g.j X) (g.j Y) := g.fuse.map f

@[instance_reducible]
def see : AF W.wired V.C :=
  g.fuse.act.seq (V.pull g.j).realize

def Moves (a : S.Move) (b : T.Move) : Prop :=
  ∀ {X Y} (f : W.arr X Y), V.stored.move b (g.map f) = g.map (W.stored.move a f)

def send (f : Shelf W) : Shelf V :=
  V.F.map g.j.unit.hom ≫ₐ g.map f ≫ₐ V.F.map g.j.unit.inv

variable {Λ : Type}

def Projects {E : Ac.{0}} [Abel E] [Measured E]
    (p : AF W.wired E) (u : Λ → AT p p) (x : Λ → Shelf V) : Prop :=
  ∃ (q : AF E V.C) (e : AI (p.seq q) g.see), q.Scales 1 ∧
    ∀ (i : Λ) (X : A),
      q.map ((u i).app (W.on X)) ≫ₐ (e.app (W.on X)).hom =
        (e.app (W.on X)).hom ≫ₐ action V (x i) (g.j X)

/-- Two tuples can be coupled over the *entire* source wired category.
The witness lives in an auxiliary heart. -/
def Sync [W.Sound] (x y : Λ → Shelf V) : Prop :=
  ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (_ : QLinear E)
    (p : AF W.wired E) (u : Λ → AT p p),
    p.Scales 1 ∧ g.Projects p u x ∧ g.Projects p u y

end Gate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
