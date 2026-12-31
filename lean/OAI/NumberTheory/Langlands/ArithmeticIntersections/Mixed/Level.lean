module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Taper.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub
public import OAI.NumberTheory.Langlands.Score.UnitLevels

/-!
# Motion level scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith} {F : GField}

def Taper.index (u : Taper) (p : Nat.Primes) (s : ℝ) : Ix :=
  Finsupp.single p (u.indexAt s)

namespace Hub

variable (x : Hub R) (u : Taper) (r : Request F) (p : Nat.Primes) (k : ℤ) (h : F.G)

/-- Join level at score s. -/
def level (s : ℝ) : x.X.Cut :=
  x.L (u.index p s) ⊔ x.slot F (u.piece r p.val k h s)

variable [LengthComplete R.G]

/-- Level score, clipped above at 1. -/
def clipped : Score x.X.Cut := .ofUnit (x.level u r p k h)

theorem clipped_range : (x.clipped u r p k h).InRange 0 1 := Score.ofUnit_range _

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
