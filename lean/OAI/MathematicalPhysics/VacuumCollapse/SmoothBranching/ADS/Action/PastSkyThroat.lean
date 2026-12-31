module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Vacuum property during reversal

From a history satisfying the actual equations, we get vacuum Einstein
in physical coordinates. This does not address the reflecting condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff

variable (y : V 4 → ESU) (f : ESU → Phase)

/-- Compact metric in coordinates. -/
def unframe (x : V 4) : Mat 4 4 :=
  pull (f (y x)).metric (ESU.coframe (y x) * jac (flat 4) ESU y x)

/-- Physical metric in coordinates. -/
def throat (x : V 4) : Mat 4 4 :=
  (ESU.z (y x) ^ 2)⁻¹ • unframe y f x

variable {y f}

class RecoverAPI : Prop where
  vacuum [StagePt] {t0 t : ℝ} {f : ESU → Phase} {y : V 4 → ESU} {x : V 4}
    (hf : Book t0 t f)
    (hy : CdAt (flat 4) ESU ∞ y x)
    (ht : (y x).1 ∈ Ioo t0 t)
    (hx : 0 < ESU.z (y x))
    (hd : (unframe y f x).det ≠ 0) :
    Coord.ricci (throat y f) x + (3 : ℝ) • throat y f x = 0

namespace Book
export RecoverAPI (vacuum)
end Book

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
