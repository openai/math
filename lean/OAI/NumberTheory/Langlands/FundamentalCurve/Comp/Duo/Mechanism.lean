module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI

/-! Setup: primal tape obtained by reversing the unit tape from a toric package. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

structure Duo (E B : Base) (L : ℝ) extends Yard E L where
  r : Reversal E.R B.R
  dual : E.Dual B r
  primal : B.P.Valid

variable {E B : Base} {L : ℝ}

namespace Duo
variable (y : Duo E B L)

abbrev e := y.tape 1
abbrev t := y.e.rev y.r B.P
abbrev pkt := y.toYard.pkt 1

lemma turns [Full E.R] [Full B.R] [ETape.ReversalAPI] : y.e.Turns y.r B.P :=
  ETape.ReversalAPI.turns (y.valid 1) y.primal y.dual.prime

/-- Flip a packet decomposition, using two sites. -/
structure Hit where
  i : ℕ
  P : Site
  Q : Site
  ne : P ≠ Q
  d : ℝ

variable [Coherent E.R]

abbrev shut (I w) (z : Hit) := (y.axis 1 I w z.i).flip z.ne z.d

abbrev iris (I w z) := y.r.g.map (y.shut I w z).iris

def Steady {G : Type} (l : y.t.Label G) : Prop :=
  ∀ I w z s, (y.iris I w z).push (l.cell I w s) ≤ l.cell I w s

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Duo
