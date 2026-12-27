module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Rotor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad.World.Pad

variable {S : World} {I J : Span} {α β γ δ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

/-- Weak Maxwell symmetry: two copies jointly rotation invariant. -/
def Round (x : S.Pad I α) : Prop :=
  ∀ a b, a^2 + b^2 = (1:ℝ) → (x.ten x).act (rotPair α a b) = x.ten x

/-- Cost of the shear adding f(source) to target. -/
def shearCost (x : S.Pad I α) (f : Matrix β α ℝ) (y : S.Pad I β) :=
  dist (x.ten y) ((x.ten y).act (shearMatrix f))

/-- Scalar dilation. -/
def dilate (x : S.Pad I α) (t : ℝ) :=
  x.act (Real.exp t • 1)

/-- Identity defect (target first), on Local. -/
def gap {α : Type} [Finite α] (x y : S.Pad I α) : ℝ :=
  x.len - (x.low y).len

end BSD.Ad.World.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
