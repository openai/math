module

public import OAI.NumberTheory.Langlands.EN.CostDefs

/-!
# Recession of specialization (defs)

Papers 1 & 4, sensors:recession and heat:arithmetic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {X : Type} [MetricSpace X] [Zero X]

namespace SunMap

variable {Y : Type} [MetricSpace Y] [Zero Y]

/-- Difference between generic squared distance and local squared distance
read at depth `T`. -/
def defect (R : SunMap X Y) (T : ℝ) (x y : X) : ℝ :=
  dist x y ^ 2 - (dist (R (dilate T x)) (R (dilate T y)) / T) ^ 2

/-- Energy discrepancy between a generic direction at depth `T` and a local
point, majorizing squared distance. -/
def heatEnergy (R : SunMap X Y) (T : ℝ) (x : X) (z : Y) : ℝ :=
  T ^ 2 * dist x 0 ^ 2 + dist z 0 ^ 2 - 2 * T * R.J x z

end SunMap

variable {V : Type} {Y : V → Type} [∀ v, MetricSpace (Y v)] [∀ v, Zero (Y v)]

/-- Height plus weighted energy. -/
def heatBudget (wt : V → ℝ) (height : X → EReal) (R : ∀ v, SunMap X (Y v))
    (s : Finset V) (T : V → ℝ) (x : X) (z : ∀ v, Y v) : EReal :=
  height x + ↑(∑ v ∈ s, wt v / (2 * T v) * (R v).heatEnergy (T v) x (z v))

end OAI.NumberTheory.Langlands.EN
