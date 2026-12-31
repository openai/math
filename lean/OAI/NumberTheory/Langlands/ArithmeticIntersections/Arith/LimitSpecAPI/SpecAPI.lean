module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-!
# Specialization through a passage

On a limit (even unrestricted), there is a specialization pairing with the
given family of specializations for all cuts.

When traveling further to a strong extension, this is not clear. We get
automatic compatibility **if the passed cuts are tight**, e.g., if the
source of that extension is dense.

Caution that density of the target of the extension alone isn't the needed
hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

class LimitSpecAPI : Prop where
  spec {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {m : Map T L}
    {l : ALim U R m} {v w} (br : PlaceBridge l.pass v w)
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good] :
    ∃ t : Specialization w, t.Good ∧ br.Spec s t
  tight {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    {v w} (br : PlaceBridge p v w)
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Specialization w) [t.Good]
    {A B} (q : Bridge p A B) {X Y} (h : q.Cut X Y) (ht : Tight U A X) (a b : ℝ) :
    br.win q a b (fun i => (s i).sp a b (A i) (X i)) = t.sp a b B Y
  dense {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
    [IsDense p.T] {v w} (br : PlaceBridge p v w)
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Specialization w) [t.Good] : br.Spec s t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
