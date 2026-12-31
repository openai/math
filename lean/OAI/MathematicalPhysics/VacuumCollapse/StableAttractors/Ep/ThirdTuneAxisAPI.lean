module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Geometry around the axis

Despite penetrating ribbons and the cavity fill, low-order estimates
hold on a tube of width H^(-.01) around the axis. On the axis itself
the low order estimates are much sharper in comparison to the aligned host.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section
open scoped Tactic.Generic

section
variable [Epoch]

/-- The estimate near the axis (Eulerian coordinates). -/
structure AxisRegular (x : ℋ (X 4)) : Prop where
  work : Ev (x ∈ work 1)
  star : ordinary.Sym (root / 7 : ℕ) gStar x 1 1
  low : ordinary.Sym (root / 7 : ℕ) g0 x 1 1
  close_star : K.g.Sym (root / 7 : ℕ) (gStar - station.g .inner) x 1
    (H.val ^ (-0.30 : ℝ))
  close : K.g.Sym (root / 7 : ℕ) (g0 - station.g .inner) x 1
    (H.val ^ (-0.30 : ℝ))

class AxisTube : Prop where
  regular (x : ℋ (X 4)) (h : H.Bd (-0.01) (x - station.orbit.ray (x 0))) :
    AxisRegular x
  regular_aligned (y : ℋ (X 4)) (h : H.Bd (-0.01) (X.tail y - Cyl.focus)) :
    AxisRegular (chart y)
  host (t : ℋ ℝ) :
    K.g.Sym (root / 7 : ℕ) (g0 - gHost) (chart (X.cons t Cyl.focus)) 1
      (K.val ^ (-80 * theta))
  part (t : ℋ ℝ) :
    K.g.Sym (root / 7 : ℕ) (g0 - gPartOn tuned) (chart (X.cons t Cyl.focus)) 1
      (K.val ^ (-80 * theta))

end

theorem axisTube : Usually AxisTube := /-impl-/ by
  generic[4] e =>
    have d := demand% Clearance.desk
    have : Ladder := demand% ladder
    have reg (x : ℋ (X 4)) (h : H.Bd (-0.01) (x - station.orbit.ray (x 0))) :
        AxisRegular x := by
      obtain ⟨hw, r⟩ := Clearance.axis_regular d h
      exact ⟨hw, r.star, r.low, r.star_gap, r.gap⟩
    exact ⟨reg, fun y h => reg _ (Clearance.axis_aligned d h),
      Clearance.pole_sharp d, Clearance.pole_part d⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
