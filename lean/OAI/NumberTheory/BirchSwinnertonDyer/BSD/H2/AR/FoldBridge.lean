module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convex

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR
open BSD.CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X]
    [CAT0 X] [IsCone X] [Tight X]

theorem fold_bridge {g : X → WithTop ℝ} {slope : ℝ} (H : IsExpense g slope) (x y : X) :
    g (plus x y) ≤ g x + g y := by
  rw [plus, H.map_scale (by norm_num), show (2:ℝ).toNNReal = 2 by norm_num, two_smul]
  exact midpoint_convex_cost g slope H.lsc H.submod H.map_shift (near x y)
    (isMix_mix in_half x y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR
