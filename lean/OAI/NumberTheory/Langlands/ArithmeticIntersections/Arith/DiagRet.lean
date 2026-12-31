module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract

/-! # Diagonal return property -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Diagonal returns from trimmed ultrapowers. Encodes realization of countable
diagrams (see `ERet`). We only ask this for **full** trimmed ultrapowers, so in
use we need the existence of these and of diagonal maps. -/
class DiagRet (R : Arith) : Prop where
  ret {I : Type} {U : UFrame I} [U.CI] {S L : Arith} [Full S] [Trimmed S] {s : Map S L}
    {l : ALim U (fun _ => R) s} {m : Map R S} (d : Diagonal l.pass m) : m.HasRet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
