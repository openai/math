module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Compatibility with designated specialization data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith} {v : R.Place} {w : S.Place}

/-- Extra condition on an arithmetic map when transporting a designated
place and its specialization. Given `m.place v = w`; automatic in the
dense case with good specializations. -/
def CarriesSpec (m : Map R S) (s : Specialization v) (t : Specialization w) : Prop :=
  ∀ a b (A : R.Bundle) (X : A.Cut),
    t.sp a b (m.bundle A) (m.g.sub X) =
      (m.reduceHom v w a b _).push (m.c.sub (s.sp a b A X))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
