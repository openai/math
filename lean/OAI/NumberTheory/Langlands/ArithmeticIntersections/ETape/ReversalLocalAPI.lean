module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalMatches


/-!
# Local reversal of colors: theorem interface

Color return values retained at matched evaluations give the correct
returns on the reversed tape.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith

class ReversalLocalAPI : Prop where
  local_turns {R S : Arith} [Full R] [Full S] {P : PrimePlaces R} {L : ℝ} {Q : PrimePlaces S}
    {t : ETape P L} {r : Reversal R S} {F : GField} {c : t.Color F}
    {p : Nat.Primes} {h : P.Eval p → F.G} {h' : Q.Eval p → F.G}
    (hc : c.Valid) (ht : t.Valid) (hq : Q.Valid)
    (hr : ∀ p, r.Reflects (P.place p) (Q.place p))
    (hl : c.LocalAt p h) (he : ∀ e f, (hr p).Matches e f → h e = h' f) :
    (c.rev r Q).LocalAt p h'

namespace Color.Valid

export ReversalLocalAPI (local_turns)

end Color.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
