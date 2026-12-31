module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Near a WKB station

Vacuum correction and connector conclusions of the PRS exactness argument.
There exist exact vacuum metrics negligibly close to the approximate metric
of the station; all such metrics (with prescribed echo) are `Intrinsic`;
and they are path-connected at our scales. "Negligible" refers to all powers
of the large parameter at all ordinary orders on the entire cylinder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

open Ultra Cyl
open scoped Topology FastInstances Render.ModuleShortcut

structure NearVac (K : Hy ℝ) (p : Hy ℕ) (G H : Hy Fabric) : Prop where
  close : CdNegl K (H - G)
  echo : Ev (Echo p H)
  vacuum : Ev (Render.grav H = 0)

structure Safe (K : Hy ℝ) (p : Hy ℕ) (G : Hy Fabric) : Prop where
  exists_near : ∃ H : Hy Fabric, NearVac K p G H
  join : ∀ A B : Hy Fabric, NearVac K p G A → NearVac K p G B →
    ∃ f : Hy (unitInterval → Fabric), Ev (f 0 = A ∧ f 1 = B) ∧
    (∀ t : Hy unitInterval, NearVac K p G (f t)) ∧
    ∀ k : ℕ, Ev (∀ t, (cdGauge k).Tendsto f (𝓝 t) (f t))
  intrinsic : ∀ H : Hy Fabric, NearVac K p G H → Ev (Render.Intrinsic 2 p H)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
