module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

/-!
# Emitter tape

P1, `toric:tape`, cf. `transfer:tape`. Emitter-side analogue of `Tape`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {R : Arith}

/-- Restriction tape in **emitter** orientation. Compared to `Tape`, directions are
reversed, argument order is the same, and we use all rational primes.
`L` denotes bandwidth on the log-frequency axis. -/
structure ETape (P : PrimePlaces R) (L : ℝ) extends TapeSource R where
  S : Box L → ℝ → R.Bundle
  ev (B : Box L) (w : ℝ) : Mor (S B w).obj (T w).obj
  res (B C : Box L) (w : ℝ) : Mor (S C w).obj (S B w).obj
  radT (p : Nat.Primes) (u w : ℝ) : Mor (T w).obj (T u).obj
  radS (p : Nat.Primes) (B : Box L) (u w : ℝ) : Mor (S B w).obj (S B u).obj
  cross (p : Nat.Primes) (B C : Box L) (w a b : ℝ) :
    Mor (P.reduce p a b (S C w).obj) (P.reduce p a b (S B w).obj)

namespace ETape

variable {P : PrimePlaces R} {L : ℝ} (t : ETape P L)

abbrev evG (B : Box L) (w : ℝ) : Mor (t.S B w).gen (t.T w).gen :=
  (t.S B w).map _ (t.ev B w)

abbrev resG (B C : Box L) (w : ℝ) : Mor (t.S C w).gen (t.S B w).gen :=
  (t.S C w).map _ (t.res B C w)

abbrev radTG (p : Nat.Primes) (u w : ℝ) : Mor (t.T w).gen (t.T u).gen :=
  (t.T w).map _ (t.radT p u w)

abbrev radSG (p : Nat.Primes) (B : Box L) (u w : ℝ) :
    Mor (t.S B w).gen (t.S B u).gen :=
  (t.S B w).map _ (t.radS p B u w)

end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections
