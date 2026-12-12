module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthCriterion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Interior
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.Circle

/-!
# GrowthCriterion
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open Pink

theorem growthCriterion [DomainLaws] [PureDomainLaws] : GrowthCriterion where
  interior := GrowthData.interior
  shore r f c h := by
    apply GrowthData.moderate
    intro Y _ _ _ x cx b bp m
    exact GrowthData.center r (p := r.X.H.loc ∘ x) (x := f ∘ x)
      (fun y => h (x y)) bp m (c.comp cx) (r.X.H.loc.continuous.comp cx)
