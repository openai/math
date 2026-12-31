module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughFields

/-!
# Facts on the cone generators

There is bracket closure with smooth coefficients, at unit cost in
the nonstandard estimates. All generators are invariant under the
mirror (wall reflection); they are tangent at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix RM Ultra
open scoped ContDiff

def invSign : ZIdx → ℝ
  | .inl (.inl _) => -1
  | _ => 1

class ZAPI : Prop where
  tangent (k : ZIdx) : IsTangent (Z k)
  mirror (k : ZIdx) (p : ESU) :
    Z k (ESU.mirror p) = ESU.mirrorRot p *ᵥ Z k p
  inversion (k : ZIdx) (p : ESU) :
    Z k (ESU.inversion p) = invSign k • (ESU.mirrorRot p *ᵥ Z k p)
  cm (k : ZIdx) : Cm ESU ∞ (Z k)
  coeff [Request] [Design] [Scene] (k : ZIdx) {b : Budget} : Coeff b 1 (Z k)
  bracket (k l : ZIdx) : ∃ c : ZIdx → ESU → ℝ,
    (∀ p, vfBracket (Z k) (Z l) p = ∑ m, c m p • Z m p) ∧
    ∀ [Request] [Design] [Scene] (m : ZIdx) {b : Budget}, Coeff b 1 (c m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
