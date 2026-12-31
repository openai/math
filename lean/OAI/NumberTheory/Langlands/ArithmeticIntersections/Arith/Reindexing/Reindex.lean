module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge

/-!
# Reindexing maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {I J : Type} {U : UFrame I} {V : UFrame J} {R : I → Arith} {S S' : Arith}

structure Reindexing (r : V.Reindex U) (p : Passage U R S)
    (q : Passage V (fun j => R (r j)) S') (m : Map S S') where
  strong : m.Strong
  bridge {A B} : Bridge p A B → Bridge q (fun j => A (r j)) (m.bundle B)
  cut {A B} (b : Bridge p A B) {X Y} :
    b.Cut X Y → (bridge b).Cut (fun j => X (r j)) (m.g.sub Y)
  mor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') (f) :
    (bridge b).mor (bridge b') (fun j => f (r j)) = m.c.map (b.mor b' f)
  tensor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') :
    bridge (b.tensor b') = ((bridge b).tensor (bridge b')).via (m.tc.mul _ _)
  unit : bridge p.unit = q.unit.via m.tc.unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
