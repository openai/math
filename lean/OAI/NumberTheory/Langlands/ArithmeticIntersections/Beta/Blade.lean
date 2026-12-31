module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Blade requests on a chamber

The chamber formulas use `Params.b`, to be taken small enough compared
with the taper data of every blade (`mixed:taper`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

/-- Blade data at a finite place. Set request slope `b := ρ*a` for the
taper, band `(x, x+ℓ]`, base `A`, color `g := 1` there. -/
structure Blade (p : Nat.Primes) where
  F : GField
  v : FinPlace F
  r : Mixed.Request F
  width : ℝ

namespace Blade

variable {p : Nat.Primes} (b : Blade p)

/-- Color at jump k; multiplication order indicated. -/
def color (k : ℤ) : b.F.G := b.r.g * b.v.arFrob ℚ ^ k

/-- Unramified, valid taper, and height parameter small enough.
Remember `r.rate p = r.b * exp r.x * log p`.
No extra congruence on the jumps needed here. -/
structure Fits (a : Params p) : Prop where
  over : b.v.p = p
  unram : b.v.absRamIdx = 1
  letter : b.r.π = p.val
  fits : b.r.Fits p b.width
  low : 100 * a.b * Real.log p.val ≤ b.r.rate p

end Blade
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
