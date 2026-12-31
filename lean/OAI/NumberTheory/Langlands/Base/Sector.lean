module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks

/-!
# Sector selection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

/-- Sector of an evaluation at a rational place. -/
def ratSector (B : Base) (w : Place ℚ) (e : (B.rat w).Eval) (F : LField) : Place F :=
  Classical.epsilon fun v => e.Picks (B.place F v)

/-- Sector of an evaluation at a rational prime. -/
def sector (B : Base) (p : Nat.Primes) (e : (B.prime p).Eval) (F : LField) : FinPlace F :=
  letI := inhabitedFinPlace F
  Classical.epsilon fun v => e.Picks (B.place F (.finite v))

end OAI.NumberTheory.Langlands.Base
