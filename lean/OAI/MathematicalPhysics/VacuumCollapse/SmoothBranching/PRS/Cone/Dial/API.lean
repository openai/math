module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Rect.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Dock

/-!
# Stop and resolution

Swap at the interior end, for the independent-radiation corollary.
Compare PRS VI.C and VI.G.

Along any suitable arc of vacuum stations, we can change the ancient
end by an adiabatic passage to the other station (`Rect.Stops`). If
that station comes with a regular core (`Center.Dock`), we can go the
whole way to a regular resolution (`Rect.Fills`). Here we work in
finite regularity and allow restriction to a smaller lens.

Additionally a core persists: having paid in advance for damping and
flatness rates at the two ends, we can still cap off a nearby, higher
regularity station—no proximity in the higher norms needed. Even
if the period changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Center Outward.Exact
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Derivative loss and minimum input order. -/
def loss : ℕ := 10 * Render.coreLevel

/-- Path with common budget (`H` for damping and also for regularity)
and common dyadic period. In addition to the solver hypotheses `VacGood`
we need temporal margins for the stopping application, and a witness
against Killing on a ball (for both applications). -/
structure Arc (H p : ℕ) (W : unitInterval → Tensor) : Prop where
  good : ∀ t, VacGood H H p (W t)
  tempered : ∀ t (x : V 4), x ∈ X → Rect.Tempered (W t) x
  cont : ∀ t, (cdGauge H).Tendsto W (𝓝 t) (W t)
  witness : Bog.SeamWitness (W 0)

class API : Prop where
  stops {H p : ℕ} {W : unitInterval → Tensor} :
    Arc H p W → Rect.Stops loss H p W
  fills {H p : ℕ} {W : unitInterval → Tensor} :
    Arc H p W → Dock H H (W 1) → Rect.Fills loss H (W 0)
  persists {H p : ℕ} {A : Tensor} :
    loss ≤ H → VacGood (H+loss) loss p A → Dock (H+loss) loss A →
      ∃ ε > 0, ∀ B q, VacGood (H+loss) (H+loss) q B →
        cdGauge loss (B-A) ε → Dock H H B

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Dial
