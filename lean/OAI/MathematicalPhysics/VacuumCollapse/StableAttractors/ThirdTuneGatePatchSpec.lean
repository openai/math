module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow

/-!
# Tuned gate charts at interaction scale

Conformal accuracy. At the center we also have exact first-order
normality. See Thread.3, Far.1.

Downstream of tuning and filling, upstream final duct construction. See
`GatePatch` for the proof (result: `gatePatches`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

section
namespace Sill

open Ep
@[expose] public section

/-- Flat template of a gate chart. -/
def model (s : Sill) (x : X 4) : Mat 4 :=
  s.omega x ^ 2 • (mink 3).pull (jac s.coords x)

/-- Cylinder metric read in the gate chart, after conformal adjustment. -/
def localMetric (s : Sill) (G : X 4 → Mat 4) : X 4 → Mat 4 :=
  pullMetric s.inv (fun x => (s.omega x ^ 2)⁻¹ • G x)

/-- Gate chart with conformal accuracy on a power-radius patch. -/
structure Patch [Epoch] (s : ℋ Sill) (G : ℋ (X 4 → Mat 4)) : Prop extends Solid s G where
  metric {x : ℋ (X 4)} :
    H.Bd (-0.7) (x - s.x) →
    ordinary.Sym 5 G x 1 1
  temporal {x : ℋ (X 4)} :
    H.Bd (-0.7) (x - s.x) → Ev (TemporalAt ⊤ G x)
  error {x : ℋ (X 4)} :
    H.Bd (-0.7) (x - s.x) →
    K.g.Sym ⊤ (G - s.model) x (fun _ => H.val) (K.val ^ (-10 : ℝ))
  flat {y : ℋ (X 4)} :
    H.Bd (-0.7) y →
    K.g.Sym ⊤ (fun y => s.localMetric G y - mink 3) y
      (fun _ => H.val) (K.val ^ (-10 : ℝ))

end
end Sill
end

namespace Ep

public class GatePatches [Epoch] : Prop where
  patch {a : ℋ Addr} (i : ℋ ℤ) :
    Ev (a ∈ board.gates) → Sill.Patch (sillAt a i) (ER.tensor g0)
  ready {p : ℋ Port} (i : ℋ ℤ) :
    Ev (board.HasPort p) →
    Sill.Ready (sillAt p.gate i) (ER.tensor g0) (optic.label p) (optic.chirp p)

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
