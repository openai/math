module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape

/-! Abbreviations for reductions. `radTR` and `radSR` put the **window prime first**. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t : Tape P L)

abbrev evR (p : Nat.Primes) (B : Box L) (w a b : ℝ) :=
  (P.reduce p a b).map (t.ev B w)

abbrev resR (p : Nat.Primes) (B C : Box L) (w a b : ℝ) :=
  (P.reduce p a b).map (t.res B C w)

abbrev radTR (p q : Nat.Primes) (u w a b : ℝ) :=
  (P.reduce p a b).map (t.radT q u w)

abbrev radSR (p q : Nat.Primes) (B : Box L) (u w a b : ℝ) :=
  (P.reduce p a b).map (t.radS q B u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
