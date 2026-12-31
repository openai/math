module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Diagonal extension existence
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class DiagonalAPI : Prop where
  wide {I : Type} {U : UFrame I} {R S : Arith}
      (l : ALim U (fun _ => R) (Map.id S)) :
    ∃ m : Map R S, Nonempty (Diagonal l.pass m)
  diag {I : Type} {U : UFrame I} {R S : Arith} [IsDense R] [Trimmed R]
      (p : Passage U (fun _ => R) S) :
    ∃ m : Map R S, Nonempty (Diagonal p m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
