module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

/-! Data in P1 `transfer:tape`. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {R : Arith}

/-- Restriction tape in **primal** orientation.
The parameter `L` is bandwidth on the log-frequency axis.

Operations are given as total families; only some parameter ranges are used by the axioms.
E.g. a radix has two width arguments and is used when `u ≤ w`.
Crossings take the window (`a` `b` endpoints) as arguments. -/
structure Tape (P : PrimePlaces R) (L : ℝ) extends TapeSource R where
  uses : Set Nat.Primes
  S : Box L → ℝ → R.Bundle
  ev (B : Box L) (w : ℝ) : Mor (T w).obj (S B w).obj
  res (B C : Box L) (w : ℝ) : Mor (S B w).obj (S C w).obj
  radT (p : Nat.Primes) (u w : ℝ) : Mor (T u).obj (T w).obj
  radS (p : Nat.Primes) (B : Box L) (u w : ℝ) : Mor (S B u).obj (S B w).obj
  cross (p : Nat.Primes) (B C : Box L) (w a b : ℝ) :
    Mor (P.reduce p a b (S B w).obj) (P.reduce p a b (S C w).obj)

namespace Tape

variable {P : PrimePlaces R} {L : ℝ} (t : Tape P L)

abbrev evG (B : Box L) (w : ℝ) : Mor (t.T w).gen (t.S B w).gen :=
  (t.T w).map _ (t.ev B w)

abbrev resG (B C : Box L) (w : ℝ) : Mor (t.S B w).gen (t.S C w).gen :=
  (t.S B w).map _ (t.res B C w)

abbrev radTG (p : Nat.Primes) (u w : ℝ) : Mor (t.T u).gen (t.T w).gen :=
  (t.T u).map _ (t.radT p u w)

abbrev radSG (p : Nat.Primes) (B : Box L) (u w : ℝ) :
    Mor (t.S B u).gen (t.S B w).gen :=
  (t.S B u).map _ (t.radS p B u w)

end Tape
end OAI.NumberTheory.Langlands.ArithmeticIntersections
