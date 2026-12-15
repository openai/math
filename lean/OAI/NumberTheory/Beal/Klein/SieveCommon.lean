module

public import OAI.NumberTheory.Beal.Klein.Params
public import OAI.NumberTheory.Beal.Pair.Sieve

/-!
# Sieving for (3,4,7): common machinery

 we build on Pair/Sieve.lean
for Bit→Nat packing. Here, the main bitsets are:

* At fixed small invariants q,h, all t in our search range that survive
  local and syzygy-square sieves.
* In a quartic-model box at fixed z, all pairs (x,y) where q(x,y,z)
  vanishes modulo several small primes.

In both cases we build the mask for a single modulus from a small tile.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

/-- Tile a mask of width `period` to total width `width`. -/
def tile (period width mask : ℕ) : ℕ :=
  copies period (width/period + 1) (mask &&& low period) &&& low width

/-- Mask from a predicate on an interval starting at zero. -/
def bits (n : ℕ) (f : ℕ → Bool) : ℕ :=
  unionBits n fun i => bif f i then Nat.shiftLeft 1 i else 0

/-- Identity on functions. To encourage sharing over small inputs,
force evaluation of the index before applying the function. -/
def memo (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.rec 0 (fun j _ => (f j).add 0) (i.add 1)

/-- All indices from 0 to n-1. -/
def loop (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n

/-- A list of independent verification targets. -/
def tasks {α : Type} (check : α → Bool) : List α → Prop :=
  List.rec True (fun a _ rest => check a = true ∧ rest)

/-- If `x` may be a `d`th power of a nonnegative integer, run a test with
its root as input. Never relies on the guess for its own sake: checks
the power equality or strict bracketing. -/
def ifPower (d depth : ℕ) (x : ℤ) (k : ℕ → Bool) : Bool :=
  (x < 0) ||
  let n := x.toNat
  let a := bisect d n depth 0
  ((a^d == n) && k a) || (a^d < n && n < (a+1)^d)

end OAI.NumberTheory.Beal.Klein.Sieve
