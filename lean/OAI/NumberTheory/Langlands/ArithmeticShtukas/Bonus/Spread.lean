module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock

/-!
# Real spread between two bonuses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {v : EraStock G} {p : Spark g} {A : Face}

/-- To compare salaries from two primes, test the discrepancy by a
real-linear functional. -/
def Bonus.spread (B C : Bonus D v) (f : ℂ →L[ℝ] ℝ)
    (d ν : I → Multiplier) (p : Spark g) (A : Face) (i : G.Pad U)
    (X : (v.hub D d p.face i).C.Obj) : ℝ :=
  f (B.read d ν p A i X - C.read d ν p A i X)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
