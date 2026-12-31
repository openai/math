module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Trip.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Rein.Route

/-!
# An interpolation bid

We specify the value of every source edge in the target category. For an EP sale
the bid will be defined using one noncanonical winning sale at each edge.
But if any two winning sales exist we'll see that their values are equal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

variable {G H : Graph} {C D : Type} [SmallCategory C] [SmallCategory D]

structure Bid (v : G.Obj → H.Obj) (g : H.Rep C) where
  val {x y} : G.edge x y → (g.obj (v x) ⟶ g.obj (v y))

variable {v : G.Obj → H.Obj} {g : H.Rep C}

namespace Bid

@[instance_reducible]
def rep (k : Bid v g) : G.Rep C :=
  ⟨fun x => g.obj (v x), fun e => k.val e⟩

def strict (p : G.Map H) (g : H.Rep C) : Bid p.obj g :=
  ⟨fun e => g.map (p.map e)⟩

variable {T A : Type} [SmallCategory T] [SmallCategory A]
variable {S : Roll G T A} {R : Roll H T A}

/-- The bid is consistent with the left/right comparison. -/
def Solves (k : Bid v g) (w : Roll.Rein S R v) :=
  ∀ {x y} (e : G.edge x y), Roll.Tuned g (w.cable e) (k.val e)

variable {k : Bid v g} {w : Roll.Rein S R v}

def Solves.ride (h : k.Solves w) : w.Ride g :=
  ⟨k.val, h⟩

end Bid

namespace Trip

variable {I J W ι : Type} [AddCommGroup W] {M : Machine I} {N : Machine J}
variable {T : Type} [SmallCategory T]
variable {P : Playbill M W ι} {Q : Playbill N W ι}
variable {B : Bridge M N} {a : Leg P G T} {b : Leg Q H T}

lemma solves_strict {p : G.Map H} (t : Trip B p.obj a b)
    (h : ∀ {x y} (e : G.edge x y), B.Matched (a.matrix e) (b.matrix (p.map e))) :
    (Bid.strict p g).Solves t.rein :=
  fun e => t.direct e _ (h e)

end Trip

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
