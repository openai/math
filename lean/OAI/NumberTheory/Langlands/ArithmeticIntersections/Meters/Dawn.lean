module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.DayDigit

/-!
# Label operations commute with embedding
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Digit

variable {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} {k : ℝ}

lemma Daylight.test {K} {σ} {F : SGFun _ (Row.core C)} {P : Casting σ p T F}
    {r : Lab K → ℝ} (d : Daylight P r k)
    {A} {x y : σ.T p A} (h : σ.test .always x y 0) : P.eval x = P.eval y := by
  simpa using d.good (.test h)

namespace Physical

variable {H : PlaceTower} {F : SGFun finiteKit.groupoid (Row.core C)}
variable {P : Casting (script H) p T F}

lemma project (d : Daylight P rate k) (D E : ALab finiteKit) [PPower p D]
    (e : D ≃+ E) {U} (h : (physical p D).valid U) :
    digit P E (Digit.project e U) = T.act (F.iso (isoGate e)) (digit P D U) :=
  d.test (Test.project D E e h)

lemma direct (d : Daylight P rate k) (D E : ALab finiteKit) [PPower p D] [PPower p E]
    {U V} (h : (physical p D).valid U) (i : (physical p E).valid V) :
    digit P (D.prod E) (Digit.direct U V) =
      T.act (F.mulIso D.lab E.lab) (T.mul (digit P D U) (digit P E V)) :=
  d.test (Test.direct D E h i)

end Physical


namespace Ordinary

variable {o : OrdFrame} {Y} {Z : Extra o Y} {F : SGFun o.kit.groupoid (Row.core C)}
variable {P : Casting (script o Y Z) p T F}
variable (d : Daylight P o.labScale.rate k) (D E : o.replica)
variable [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
include d

open _root_.Filter Lab in
lemma project (f : ∀ i, D.seq i →+ E.seq i) (e : Gate D.obj.lab E.obj.lab)
    (r : D.obj.lab.Reps E.obj.lab e (fun i => f i))
    (b : ∀ᶠ i in o.U.f, Function.Bijective (f i))
    {U} (h : (o.digit p D).valid U) :
    digit P E (fun i => Digit.project (f i) (U i)) = T.act (F.iso e) (digit P D U) :=
  d.test (Or.inl ⟨rfl,.project D E f e r b h⟩)

lemma direct {U V} (h : (o.digit p D).valid U) (i : (o.digit p E).valid V) :
    digit P (D.prod E) (fun j => Digit.direct (U j) (V j)) =
      T.act (F.mulIso _ _) (T.mul (digit P D U) (digit P E V)) :=
  d.test (Or.inl ⟨rfl,.direct D E h i⟩)

end Ordinary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

