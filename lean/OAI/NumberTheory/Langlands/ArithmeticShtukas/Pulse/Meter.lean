module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.AbovePrime

/-!
# Notation by prime and by sector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections Meters

/-- Arithmetic horizontal locus (at E), used as a predicate. -/
abbrev Region {R : Arith} (N : Sky finiteKit R) :=
  ∀ (A : Lab finiteKit), State N.gen A → Prop

/-- The evaluated meter. -/
abbrev Meter (B : Base) (N : Sky finiteKit B.R) :=
  ∀ p, ∀ ω : (B.prime p).Eval, PhysicalModel p (N.fiber ω)

/-- At a prime sector. -/
abbrev spot (B : Base) {E : GField} {p : Nat.Primes} (v : AbovePrime E p) :=
  B.place E.toLField (.finite v.val)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
