module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Blade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop

/-!
# Belt

The blade data on the quotient of the active tape at the blade width,
allowing arbitrary restriction to a saturated subbundle containing
the increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Arith Mixed

variable {p : Nat.Primes} {R : Arith}

namespace Blade
variable (b : Blade p) (s : Spindle R)

/-- The static slot. -/
def slot : (s.X b.width).Cut := s.slot b.width b.F b.r.A

/-- Quotient by saturation. -/
def Q : R.Bundle := (s.X b.width).drop (b.slot s)

def proj : Mor (s.X b.width).obj (b.Q s).obj := (s.X b.width).dropProj (b.slot s)

def drop : Mor (s.X b.width).gen (b.Q s).gen := (s.X b.width).map _ (b.proj s)

/-- Through-unit levels of the ramp, on the quotient. Level zero is
the full increment. -/
def level (k : ℤ) (u : ℝ) : (b.Q s).Cut :=
  (b.drop s).push (s.slot b.width b.F (b.r.level p k (b.color k) u))

def span (a : Params p) : (b.Q s).Cut :=
  (insert a.j a.K).sup (fun k ↦ b.level s k 0)

def mass : ℝ := (b.r.a - b.r.b / 2) * b.r.area

end Blade

structure Belt (p : Nat.Primes) (s : Spindle R) where
  b : Blade p
  X : R.Bundle
  inc : Mor X.obj (b.Q s).obj

namespace Belt

variable {s : Spindle R} (L : Belt p s)

def arrow : Mor L.X.gen (L.b.Q s).gen :=
  L.X.map _ L.inc

def level (k : ℤ) (u : ℝ) : L.X.Cut :=
  L.arrow.pull (L.b.level s k u)

/-- Belt validity. -/
structure Fits (a : Params p) : Prop where
  blade : L.b.Fits a
  monic : L.inc.Monic
  saturated : IsBundle L.inc.range.quot
  cover : L.b.span s a ≤ L.arrow.range

end Belt

/-- The full quotient, an allowable belt when blade fits. -/
def Blade.full (b : Blade p) (s : Spindle R) : Belt p s where
  b := b
  X := b.Q s
  inc := aid _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
