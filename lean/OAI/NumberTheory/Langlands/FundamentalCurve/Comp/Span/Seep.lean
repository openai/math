module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Estuary

/-!
# Specialization gap estimate
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]
variable (s : Span B) (X Y Z : B.R.Bundle)


namespace Span
open Audit Ripple

variable {X}

lemma intercept {x y} (p : X.Rational x) (q : X.Rational y) :
    rk (s.sp X x ⊓ s.sp X y) - rk (s.sp X (x ⊓ y)) ≤
      charge X x + charge X y - charge X (x ⊓ y) - charge X (x ⊔ y) := by
  have := (⟨X, aid _, y⟩ : Till X).claim_one p q s
  simpa only [Till.loss,Till.cash,Till.toll,Till.next,Till.demand,Till.out,Till.g,
    Bundle.map_aid,AF.map_aid,Mor.aid_pull,Mor.aid_push] using this

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span
