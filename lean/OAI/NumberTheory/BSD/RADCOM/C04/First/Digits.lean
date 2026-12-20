module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Radix
public import OAI.NumberTheory.BSD.RADCOM.C04.DigitIndex

/-!
# First digit data

Operations for the single prime and the combined index.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape C04 OAI.NumberTheory.HeckeWeil.AR

/-- Combined multiplier. -/
def combined (x : DI) (i : ℕ) : ℕ :=
  ∏ p ∈ x.support, (radix p (x p)).val i

namespace IMat
variable {M : WeightPlan}

def radixMat (d : Dim M) (p : Nat.Primes) (s : ℝ) : IMat d d :=
  scalar d fun i => (radix p s).val i

def digitsMat (d : Dim M) (x : DI) : IMat d d :=
  scalar d fun i => combined x i
end IMat

variable (T : First) (d : Dim T.M)

/-- Shift by prime radix; arguments include both widths to avoid casts. -/
def rad (p : Nat.Primes) (s w u : ℝ) :=
  T.mat (IMat.radixMat d p s) w u

/-- Shift by combined radix. -/
def dig (x : DI) (w u : ℝ) :=
  T.mat (IMat.digitsMat d x) w u

/-- Kernel for one prime; saturates at full width. -/
def pcut (p : Nat.Primes) (s w : ℝ) : T.L d w :=
  if s ≤ w then (T.rad d p s w (w-s)).ker else ⊤

/-- Cut of a digit index. -/
def dcut (x : DI) (w : ℝ) : T.L d w :=
  ⨆ p, T.pcut d p (x p) w

/-- Digit flag; uniform law on [0,1]. -/
def digit (p : Nat.Primes) (w : ℝ) : (T.arith d w).X :=
  assemble _ fun t =>
    if t ≤ 0 then ⊤ else if t ≤ 1 then T.pcut d p ((1-t)*w) w else ⊥

end OAI.NumberTheory.BSD.RADCOM.First
