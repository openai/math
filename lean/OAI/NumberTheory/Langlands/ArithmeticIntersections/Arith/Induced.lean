module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-! # Componentwise maps -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}

structure Induced (a : ∀ i, Map (R i) (S i)) (p : Passage U R T)
    (q : Passage U S T') (m : Map T T') where
  strong : m.Strong
  bridge {A B} : Bridge p A B → Bridge q (fun i => (a i).bundle (A i)) (m.bundle B)
  cut {A B} (b : Bridge p A B) {X Y} :
    b.Cut X Y → (bridge b).Cut (fun i => (a i).g.sub (X i)) (m.g.sub Y)
  mor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') (f) :
    (bridge b).mor (bridge b') (fun i => (a i).c.map (f i)) = m.c.map (b.mor b' f)
  tensor {A B A' B'} (b : Bridge p A B) (b' : Bridge p A' B') :
    ((bridge b).tensor (bridge b')).mor (bridge (b.tensor b'))
      (fun i => ((a i).tc.mul _ _).hom) = (m.tc.mul _ _).hom
  unit : q.unit.mor (bridge p.unit) (fun i => (a i).tc.unit.hom) = m.tc.unit.hom

class InducedAPI : Prop where
  induce {I : Type} {U : UFrame I} {R S : I → Arith} {T T' L : Arith}
      {s : Map T L} [IsDense T] [Trimmed T]
      (a : ∀ i, Map (R i) (S i)) (h : ∀ i, (a i).Strong)
      (l : ALim U R s) (q : Passage U S T') :
    ∃ m, Nonempty (Induced a l.pass q m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
