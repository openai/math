module

public import OAI.NumberTheory.Langlands.ED.Code.Defs

/-!
# Translation on homogeneous codes
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands.ED Torsion Code
open scoped Matrix

variable {d : Type} [Fintype d]

def offset [Phases] (W : Width d) (c : d → P) (f : (d → P) → K0) (x : d → P) : K0 :=
  f (x+c) / phase 1 (star c ⬝ᵥ (W.val *ᵥ x))

/-- Property of translation needed here. -/
def OffsetLaw [Division] [TorsionData] [Phases] : Prop :=
  ∀ {d : Type} [Fintype d] (W : Width d), W.Nonneg →
    ∀ (c : d → P) {f}, f ∈ gamma W → offset W c f ∈ gamma W

end OAI.ArithmeticGeometry.Langlands.Script
