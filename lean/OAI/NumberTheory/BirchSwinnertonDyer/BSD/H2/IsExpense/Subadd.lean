module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR.FoldBridge

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open BSD.CAT

-- Uniform hypotheses with prox lemmas (two instances not needed here).
/-- Homogeneous submodular costs are subadditive. -/
theorem IsExpense.subadd {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    [Zero X] [Based X] [CAT0 X] [IsCone X] [Tight X] [CompleteSpace X]
    {g : X → WithTop ℝ} {slope : ℝ} (H : IsExpense g slope) (x y : X) :
    g (plus x y) ≤ g x + g y := by
  exact AR.fold_bridge H x y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
