module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Diagonal maps

For a passage with constant source. Includes as a special case compatibility of
a passage on singleton index with a prescribed strong map.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable {I : Type} {U : UFrame I} {R S : Arith}

structure Diagonal (p : Passage U (fun _ => R) S) (m : Map R S) where
  strong : m.Strong
  bridge (A : R.Bundle) : Bridge p (fun _ => A) (m.bundle A)
  cut (A : R.Bundle) (X : A.Cut) : (bridge A).Cut (fun _ => X) (m.g.sub X)
  mor (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (bridge A).mor (bridge B) (fun _ => f) = m.c.map f
  tensor (A B : R.Bundle) :
    bridge (A.tensor B) =
      ((bridge A).tensor (bridge B)).via (m.tc.mul A.obj B.obj)
  unit : bridge R.unit = p.unit.via m.tc.unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
