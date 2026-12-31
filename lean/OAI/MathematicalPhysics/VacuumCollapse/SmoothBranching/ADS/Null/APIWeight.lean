module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIEra

/-!
# Magnitude on the characteristic cone

For the diagonal density of ADS Xray, conversion factor between
spatial frequency magnitude and full spacetime magnitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Action

def covSize [StagePt] (y : ESU) (a : S2) : ℝ :=
  rad (rootCov (solderMetric (bothSolder pump y)) .pos a.val)

/-- Factoring the full magnitude by the spatial magnitude. -/
structure CovSizeLaw [StagePt] [Period] (C : ℝ) : Prop where
  bound (y a) : covSize y a ∈ Set.Icc 1 2
  lip (y y' a a') : |covSize y a - covSize y' a'| ≤ C * (dist y y' + dist a a')
  per : Per covSize
  factor (y s ξ) :
    rad (rootCov (solderMetric (bothSolder pump y)) s ξ) =
      covSize y (direction s ξ) * rad ξ

class CovSizeAPI [Request] [Design] [Scene] [Stage] : Prop where
  law : ∃ C : ℝ, 0 < C ∧ Ev (CovSizeLaw C)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
