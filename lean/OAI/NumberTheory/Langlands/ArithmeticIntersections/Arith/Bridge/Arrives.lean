module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-! # Arriving arrows in bundle notation -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S}
  {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y} {c : Bridge p C Z} {d : Bridge p D W}

/-- Passing arrows along bridges, with bundle-category arrow types. -/
noncomputable def morB (a : Bridge p A X) (b : Bridge p B Y)
    (f : ∀ i, Mor (A i).inB (B i).inB) : Mor X.inB Y.inB := a.mor b f

/-- Equational shorthand in the bundle category. -/
def Arrives (a : Bridge p A X) (b : Bridge p B Y)
    (f : ∀ i, Mor (A i).inB (B i).inB) (g : Mor X.inB Y.inB) : Prop :=
  a.morB b f = g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
