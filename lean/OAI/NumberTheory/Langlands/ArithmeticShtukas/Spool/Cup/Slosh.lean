module

public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Picks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

/-! Billing condition at primes in the hot window. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open ArithmeticIntersections

variable {G : Type} [TopologicalSpace G] [Group G]
variable {B : Base} {E : GField} {M : Type}
variable (c : Cup G) (m : PrimeMotion B.P G)

noncomputable def due (a : TimeGroup G) (i : Cell E) : ℝ :=
  a.scale * c.fill * deltaPrime i.1

def Hit (b a : TimeGroup G) (i : Cell E) : Prop :=
  i.1 ∈ m.retained ∧ ∃ e : B.P.Eval i.1, e.Picks (posts B i) ∧ a / m.alpha i.1 e / b ∈ c.hot

def Solid (b a : TimeGroup G) (i : Cell E) : Prop :=
  i.1 ∈ m.retained ∧ ∀ e : B.P.Eval i.1, e.Picks (posts B i) → a / m.alpha i.1 e / b ∈ c.hot

structure Sloshes (z : M → TimeGroup G) (t : Request M (Cell E)) : Prop where
  high : ∀ x : ℝ, ∃ b, t.low b ∧ x ≤ (z b).1.toAdd
  claim : ∃ D : Finset Nat.Primes, ∀ b a (i : Cell E), i.1 ∉ D →
    c.Hit m (z b) (z a) i →
    c.Solid m (z b) (z a) i ∧ t.claim b a i (c.due (z a) i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
