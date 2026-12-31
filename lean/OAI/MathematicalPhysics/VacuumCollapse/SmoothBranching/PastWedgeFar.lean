module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.Wedge

/-!
# Far interface of both static charts

Verifies that both choices of DN radius-label (`Static.Defs` and
`Past.Wedge`) work as regular references for far evolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

namespace Static

class RefAPI : Prop where
  bounds (k : ℕ) {m T : ℝ} : 0 ≤ m → 20000 * m < Real.exp (-T) →
    ∃ C : ℝ, 0 < C ∧ ∀ b (z : V 4), z 0 ∈ Set.Icc 0 (53/25) → z 1 ≤ T →
      ‖sp (sp z)‖ ≤ 8 → Far.RefBoundsAt k (Far.localMetric b (h m)) z C
  ref (k : ℕ) {m T : ℝ} : 0 ≤ m → 20000 * m < Real.exp (-T) →
    Far.Ref k (h m) (53/25) T

end Static
namespace Past.Wedge

class RefAPI : Prop where
  ref (k : ℕ) {m T : ℝ} : 0 ≤ m → base m < Real.exp (-T) →
    Far.Ref k (h m) (101/100) T
  tr_scri {m : ℝ} {b : Bool} {z : V 4} :
    Zone m (Far.stereo b z) → z 0 = 0 → Far.trS (Far.localMetric b (h m)) z = 1
  radial {m T : ℝ} (b : Bool) :
    0 ≤ m → base m < Real.exp (-T) →
    Far.RadialTrace (Far.localMetric b (h m)) 1 T

end Past.Wedge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
