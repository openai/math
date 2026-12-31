module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso

/-!
# Square on diagonals

A strong map extends to an essentially commutative square
on trimmed ultrapowers (commuting up to tensor isomorphism).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class DiagonalSquareAPI : Prop where
  square {I : Type} {U : UFrame I} [U.CI]
      {R S T T' L L' : Arith} [R.Full] [R.Trimmed] [S.Full] [S.Trimmed]
      [T.Full] [T.Trimmed] [T'.Full] [T'.Trimmed]
      {s : Map T L} {s' : Map T' L'} {a : Map R S} (h : a.Strong)
      {l : ALim U (fun _ => R) s} {l' : ALim U (fun _ => S) s'}
      {b : Map R T} {c : Map S T'} (d : Diagonal l.pass b) (d' : Diagonal l'.pass c) :
    ∃ m : Map T T', m.Strong ∧ Nonempty (MapIso (b.seq m) (a.seq c))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
