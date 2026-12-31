module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalPlace

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem HaveReversePlaces.proved : HaveReversePlaces := by
  constructor
  intro R S P r
  let Q : PrimePlaces S :=
    ⟨fun p => r.place (P.place p),fun p => (r.reflects _).spec (P.spec p)⟩
  have rel (p) : r.Reflects (P.place p) (Q.place p) := r.reflects _
  refine ⟨Q,rel,fun s v => ⟨?_,?_,?_⟩⟩
  · intro p hp
    exact v.weight hp
  · intro p q hp hq ne
    exact (rel p).coprime (rel q) (v.coprime hp hq ne)
  · intro p hp
    have := v.spec hp
    exact (rel p).spec_good (P.spec p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
