module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMPredict
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AtMinus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Welcome
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.LawBridgeAddress

/-!
# The guarantee behind an old booking

We will allow a pulse experiment driven by approximating old
material only if there really is an old spacetime with the right
properties. The certificate is the hearth used for the physical
spacetimes, tied to the departure data and carrying a row reply.
The marking of past null infinity accompanies us via a bridge;
we guarantee here how the entire recovered news can be read,
given a late-only addition and geometric evidence on that side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.ADS _root_.Star SmoothBranching.ADS.Star
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Physical AP AP.Scri

structure Guarantee (row : Star.Row) (x : Aim) (a : ℝ) (B : AP.Scri.Bridge)
    (u : Booking) (h : Hearth) : Prop where
  mass : h.M = row.mass
  scale : h.R = B.R
  v : h.b.v = a
  edge : h.b.edge = u.e.edge
  eps : h.ε = u.e.ε
  reply : row.reply h.c
  zero : h.c.lam = 0
  valid : Hearth.Fuel h.c → h.Valid
  pins : x.Pins (h.b.addr h.f.G)
  metric : ∃ r > 0, ∀ p ∈ u.e.ribbon a r, h.f.a (event p) = gmat 1 (u.e.u p) p
  reads {G S T L} {y : Notice} : Sweep T L → T =ᶠ[𝓝 a] straight → y.Late B a →
    Notice.Good (u.x + y) → AtMinus a L S G →
    (∀ p : Sky, a ≤ p.1 → p.2 ≠ 0 → S p = B.aimed (Notice.σ (u.x + y)) T p) →
    h.Reads G (Notice.f (u.x + y))

def warranty (row : Star.Row) (x : Aim) (G : Mat 4 4) : Seal :=
  fun a B u => B.restSky.Uses G ∧ ∃ h, Guarantee row x a B u h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
