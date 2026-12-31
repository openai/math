module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.RouteBeaconFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Loc.RouteBeaconClear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Ability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteRecord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreSafe

/-!
# Passage from WKB to exact stations

Contract for the last step of the pointwise construction for PRS IV.
The input, from geometric optics, is an approximate candidate; the
output allows true solutions including local exact connectors. Gap and
rank diagnostics are required where the relevant tests have been set
up, and must apply *arbitrarily on the connectors* too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Cyl Control
open Control.Games Outward.Exact
open Stab.Laser.GlobalK (Limited)

structure Demonstrates (w : Theater) (d : Hy Gain) (H : Hy Fabric) : Prop where
  clean (m : ℕ) : Ev (Clean m w.site.ticks H)
  glows (β : Hy ℝ) : w.ClearCircle w.anchor.toll d β →
    ∀ m : ℕ, Ev (Glows m w.site.ticks ⟨H, w.site.T, β⟩)
  rise (β γ : Hy ℝ) : w.ClearJump w.anchor.toll d β γ →
    ∀ m : ℕ, Ev (Rise m w.site.ticks ⟨H, w.site.T, β⟩ γ)

structure Enabled (F : Gate.Model) : Prop where
  passage (w : Theater) (d : Hy Gain) (G : Hy Fabric) :
    w.Full → Limited d → F w d G →
      Safe w.site.K w.site.ticks G ∧
      ∀ H : Hy Fabric, NearVac w.site.K w.site.ticks G H → Demonstrates w d H

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon
