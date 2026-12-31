module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CorePrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactCoreScribe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickSpec

/-!
# Exact correction step

Interface for correcting approximate stations and connecting nearby exact
ones, on the route for PRS. At one station: the linear high-order split
solver is required both here and to verify intrinsic regularity at the
resulting exact metrics. The other linear ingredients are a regular
divergence inverse on the overlap, a chamber wave write-head matching
principal symbol, and an auxiliary actuator (for constraint recovery).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

open Render Cyl House
open Ultra hiding Box

structure Ready (D : Desk) (G : Hy Fabric) (R : Bool → Hy (V 4 → ℝ)) (B : Hy Box) :
    Prop where
  raw : D.RawOK
  cover : Desk.Cover R
  gust : D.Gust G R
  residual : CdNegl D.K (grav G)
  std : Std 1 B
  playing : Ev (B.Playing D.p)
  scribe : Scribe (Budget.poly 0 D.K) D.p D.d G
  seas : Seas (Budget.poly 0 D.K) D.p G
  prism {H : Hy Fabric} : CdNegl D.K (H - G) → D.Gust H R →
    Prism (Budget.poly 0 D.K) D.p D.d H B
  aux {H : Hy Fabric} : D.GustLow H R → Ev (IsCd 500000 H) →
    Ev (Brick.Safe D.p D.d H B)

class CoreAPI : Prop where
  safe {D : Desk} {G : Hy Fabric} {R : Bool → Hy (V 4 → ℝ)} {B : Hy Box} :
    Ready D G R B → Safe D.K D.p G

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
