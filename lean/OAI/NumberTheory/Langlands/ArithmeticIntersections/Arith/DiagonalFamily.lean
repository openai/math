module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI

/-!
# Varied diagonal maps

Compatibility with a varying family of strong maps with a fixed source.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {I : Type} {U : UFrame I} {O : Arith} {R : I → Arith} {S : Arith}

structure DiagonalFamily (p : Passage U R S) (m : ∀ i, Map O (R i)) (n : Map O S) where
  strong : n.Strong
  bridge (A : O.Bundle) : Bridge p (fun i => (m i).bundle A) (n.bundle A)
  cut (A : O.Bundle) (X : A.Cut) : (bridge A).Cut (fun i => (m i).g.sub X) (n.g.sub X)
  mor (A B : O.Bundle) (f : Mor A.obj B.obj) :
    (bridge A).mor (bridge B) (fun i => (m i).c.map f) = n.c.map f
  tensor (A B : O.Bundle) :
    ((bridge A).tensor (bridge B)).mor (bridge (A.tensor B))
      (fun i => ((m i).tc.mul A.obj B.obj).hom) = (n.tc.mul _ _).hom
  unit : p.unit.mor (bridge O.unit) (fun i => (m i).tc.unit.hom) = n.tc.unit.hom

class DiagonalFamilyAPI : Prop where
  wide {I : Type} {U : UFrame I} {O : Arith} {R : I → Arith} {S : Arith}
      (l : ALim U R (Map.id S)) (m : ∀ i, Map O (R i)) (h : ∀ i, (m i).Strong) :
    ∃ n, Nonempty (DiagonalFamily l.pass m n)
  diag {I : Type} {U : UFrame I} {O : Arith} {R : I → Arith} {S : Arith}
      [IsDense O] [Trimmed O]
      (p : Passage U R S) (m : ∀ i, Map O (R i)) (h : ∀ i, (m i).Strong) :
    ∃ n, Nonempty (DiagonalFamily p m n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
