module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Price of tensors presented by views
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

/-- Price of the corresponding tensor. -/
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

/-- Price with the full central label, coefficients all one. A real number
when X nonempty; we use the dummy real value 0 if X empty.
We center automatically even if not done in the view argument. -/
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
