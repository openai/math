module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import OAI.NumberTheory.Langlands.PrimeDefs

/-! Depths of slot radices and crossings. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {L : ℝ}

def Box.lowerDepth (B : Box L) (p : Nat.Primes) (s : ℝ) : ℝ :=
  max (s - B.age * logPrime p) 0 * B.band.lower

def Box.upperDepth (B : Box L) (p : Nat.Primes) (s : ℝ) : ℝ :=
  (s + B.age * logPrime p) * B.band.upper

def crossDepth (p : Nat.Primes) (B C : Box L) : ℝ :=
  (B.age - C.age) * logPrime p * min B.band.lower C.band.lower

/-- A window on which there is to be a crossing from `B` to `C` with shift by
`j` periods. -/
structure Cross (p : Nat.Primes) (j : ℤ) (B C : Box L) (a b : ℝ) : Prop where
  band : C.band = B.band.shift (j * logPrime p)
  age : C.age < B.age
  le : a ≤ b
  bound : b - a ≤ crossDepth p B C

end OAI.NumberTheory.Langlands.ArithmeticIntersections
