module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Assembly input for mixed:raw
One narrow ordinary BX solution, jointly marked with a member of
a pool closed under passage to suitable home bases. In output, no
ordinary data are required, only a (potentially different) member
of same pool.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

class AssemblyAPI : Prop where
  weave [HaveSun] {B : Base} [B.Valid] {T : PlaceTower}
    {C : GField → ℝ} {o : OrdFrame} {D : BX.Ordinary B T C o}
    {P : Pool B} {m : Marking B} :
    D.Correct → P.Gathers → m ∈ P → Marking.Joint (D.marking ⊔ m) →
      P.Spools T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
