module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.ColorReverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Priced
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Turning emitter tapes into primal tapes

Theorem interface `ETape.ReversalAPI`. See also the later interface for reversing
local statements.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open Arith

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Guarantees about turning a valid emitter tape into a primal one. -/
structure Turns (t : ETape P L) (r : Reversal R S) (Q : PrimePlaces S) : Prop where
  valid : (t.rev r Q).Valid
  full : (t.rev r Q).Full
  ev_epic {B : Box L} {w} : B.mass < w → ((t.rev r Q).ev B w).Epic
  res_epic {B C} (w) : C ≤ B → ((t.rev r Q).res B C w).Epic
  label {F : GField} {c : t.Color F} : c.Valid → (c.rev r Q).Valid
  priced {F : GField} {c : t.Color F} : c.Valid → (c.rev r Q).Priced F
  /-- Kernel in width `w` for any age/log-frequency box with any color mask.
  The annihilator of what those conditions span on the emitter side. -/
  kernel_bar {F : GField} {c : t.Color F} (hc : c.Valid) {w} (hw : 0 ≤ w) (B : Box L)
    {s : Set F.G} (hs : MeasurableSet s) :
    (c.rev r Q).kernel w (B.bar hs) = r.cut ((t.evG B w).push (c.cell B w s))

class ReversalAPI : Prop where
  turns {R S : Arith} [Full R] [Full S] {P : PrimePlaces R} {L : ℝ} {Q : PrimePlaces S}
    {t : ETape P L} {r : Reversal R S} :
    t.Valid → Q.Valid → (∀ p, r.Reflects (P.place p) (Q.place p)) → t.Turns r Q

namespace Valid

export ReversalAPI (turns)

end Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
