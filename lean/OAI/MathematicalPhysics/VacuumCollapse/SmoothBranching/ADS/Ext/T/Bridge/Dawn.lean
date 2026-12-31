module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Stair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.WeylAxis

/-!
# Main-lane waste sector

Although there are iterative corrections, already at dawn there
is a stress source. Part of it lives in very small disks standing
in for the whole private systems. It must be economical not only
to transit around these systems but also to handle conservation of
stress as we update. Hence the geometric provisions for clearance,
cones, reaching vertical terminals, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Stage Silo Room.Station Glide

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

section

variable [Zoom] (m : Magnitude)

def Tiny (x : KV 4) : Prop :=
  |AxK.srad x - m.rad| ≤ m.s * m.pow (s 299) ∧ |x 3| ≤ m.h

structure Sector (b : Ann K) (off : KV 4 → K) (g : Hy (Ground ℝ)) : Prop where
  main {x} : b.level x ≤ 0.1 * (b.a * b.wide) → Tiny m x ∧ off x ≤ -1.5
  near {x} : b.Near (b.pitch x) → |AxK.srad x - 3| ≤ 0.01 ∧ off x ≤ -1.5
  satellite {x} : -1 ≤ off x →
    Tiny m x ∧
    let a : Belt := ⟨m, .main⟩
    (∃ t z, a.send t z (a.find x) = x) ∧
      (a.find x 0 ≤ K.real Loop.padLeft ∨ K.real Loop.padRight ≤ a.find x 0)
  radial_gap (x y) : b.level x ≤ 0.1 * (b.a * b.wide) → -1 ≤ off y →
    m.pow (1.05 * hVal) ≤ |AxK.srad x - AxK.srad y|
  star_main (r : K) : |r| ≤ 0.1 * (b.a * b.wide) →
    Canals.Excellent (m.h^2) m.h.sqrt {x | b.level x ≤ r}
      {x | b.level x < r} {x | b.level x ≤ -(b.a * b.wide)}
  star_satellite (r : K) : |r| ≤ 1 →
    Canals.Excellent (m.h^2) m.h.sqrt {x | r ≤ off x} {x | r < off x} {x | 1.5 ≤ off x}
  region : Ev (Ell.Region (Function.support g.SD))
  disk {x} : x ∈ Canals.hull (Function.support g.SD) → ∀ y ∈ Canals.stack x,
    Tiny m y ∧ (1.5 ≤ off y ∨ b.level y ≤ -(b.a * b.wide))
  source {x} : x ∈ Canals.hull (Function.support g.S) →
    Tiny m x ∧ (1.5 ≤ off x ∨ b.level x ≤ -m.pow (s 579.6))
  gauge {x} : x ∈ Canals.hull (Function.support g.H) →
    Tiny m x ∧ (1.5 ≤ off x ∨ b.level x ≤ m.pow (s 579))
  active {x} :
    |AxK.srad x - 3| ≤ 0.386 → off x ≤ 1 → -m.pow (s 579.61) ≤ b.level x →
    let v := (Ground.shadow g).venue
    EE.Spot.ricci v x = 0 ∧ Ell.Orbit.Z v x = 0

structure Resources (w : ℝ) (g : Ground K) : Prop where
  source : Ell.KSourceM w g.S
  gauge : Ell.KSourceV w g.H
  disk : Ell.KSourceM w g.SD

end

variable [Backdrop] [Vista]

class Dawn [Early] : Prop where
  sector : Sector .base Early.annK off dawnGround
  resources : Resources (s 579.75) dawnGroundK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
