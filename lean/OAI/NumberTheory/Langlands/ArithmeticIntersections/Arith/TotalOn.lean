module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal

/-!
# Torsion degree on an evaluation event
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory
open scoped Ac ENNReal

/-- Contribution to total torsion degree from evaluations in `s`. -/
def Place.totalOn {R : Arith} (v : Place R) (s : Set v.Eval) (X : R.C) : ℝ :=
  v.weight * ∫ e in s, (e.loss X).toReal ∂v.law

class TotalOnKit (R : Arith) : Prop extends TraceKit R, TotalKit R where
  isBoundedSize_totalOn (v : Place R) (s) : IsBoundedSize (v.totalOn s)
  totalOn_le (v : Place R) (s) (X) [IsTorsion X] : v.totalOn s X ≤ v.total X
  totalOn_univ (v : Place R) (X) [IsTorsion X] : v.totalOn Set.univ X = v.total X
  lintegral_loss (v : Place R) (s) (X) [IsTorsion X] :
    ENNReal.ofReal v.weight * ∫⁻ e in s, e.loss X ∂v.law = ENNReal.ofReal (v.totalOn s X)
  lowerSemicontinuous_loss (v : Place R) (X) :
    LowerSemicontinuous (fun e : v.Eval => e.loss X)
  loss_lt_top_ae (v : Place R) (X) [IsTorsion X] : ∀ᵐ e ∂v.law, e.loss X < ∞
  integrable_loss (v : Place R) (X) [IsTorsion X] :
    Integrable (fun e => (e.loss X).toReal) v.law
  loss_eq_of_totalOn_eq (v : Place R) {X Y} [IsTorsion X] [IsTorsion Y] {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, v.totalOn s X = r * v.totalOn s Y) :
    ∀ᵐ e ∂v.law, e.loss X = ENNReal.ofReal r * e.loss Y
  totalOn_tensor_le [SlopeTensor R] (v : Place R) {X} (Y) [IsTorsion Y] {s} {r : ℝ}
    (h : ∀ᵐ e ∂(v.law.restrict s), e.slope X 0 ≤ r) :
    v.totalOn s (X ⊗ₒ Y) ≤ r * v.totalOn s Y

namespace Place
export TotalOnKit (isBoundedSize_totalOn totalOn_le totalOn_univ lintegral_loss
  lowerSemicontinuous_loss loss_lt_top_ae integrable_loss loss_eq_of_totalOn_eq
  totalOn_tensor_le)
end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
