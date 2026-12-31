module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Setup.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.MeasureRecords
public import OAI.MathematicalPhysics.VacuumCollapse.VICoreOut

/-!
# Early assembly

From placements of the chart pieces to the early causality, exits and
launch of the measurement. See `Setup.scene` for trimming and `Scene.Morning` for the exit
interface.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open Set Filter SmoothBranching.World
open scoped Topology ContDiff Matrix

/-- Bounding curvature off the two unbounded tiles. -/
def Hearth.BoundedBy (a : Hearth) (K : ℝ) : Prop :=
  (∀ q ∈ a.b.past.K ∩ NP.inside, |a.pastG.kretsch q| ≤ K) ∧
  (∀ q ∈ Panel.bump, |a.fire.kretsch q| ≤ K) ∧
  (∀ q ∈ a.b.late.K, |a.futureG.kretsch q| ≤ K)

/-- Shared across changes to the late pulse. -/
def Hearth.Kmax (a : Hearth) : ℝ :=
  Classical.epsilon a.BoundedBy

namespace Setup

section
variable {a : Hearth} {beacon : Law.Beacon} {b : Pulse.Ferry}
variable (u : Setup a beacon b)

/-- The fully stitched setup. -/
structure Joined : Prop where
  hearth : a.Valid
  tab : u.X.Ok 0 40 univ
  reg : u.X.h.Regular 1 univ
  seat : u.seat.OK a
  joint : u.seat.Joint a a.joint
  foot : u.foot.Yes
  meets : u.seat.Meets a u.foot.K u.foot.pp
  seam : b.v0 = a.b.v
  height : ∀ n, rad n = 1 → b.height b.v0 n = a.b.edge n

structure Input (f : News) (m : V 4 → Mat 4 4) : Prop extends u.Joined where
  cert : ∃ k, 100 ≤ k ∧ CoreOut.Cert k a.c
  live : beacon.Live a.c
  steep : Law.Steep a.c
  finale : Finale b.R m b.hF
  edge : (stage m).Edge 1 b.f
  harbor : ∃ C e, Harbor u.X u.minus f C e ∧ (e : V 4 → u.X.N) =ᶠ[𝓝 0] u.seat.past

structure Ready (f : News) (m : V 4 → Mat 4 4) : Prop extends u.Input f m where
  deck : (u.deck m).Ok
  morning : u.scene.Morning
  sourced : Sourced u.scene.g u.scene.dawn f
  vacuum : u.scene.g.RicciFlat 40 u.scene.W
  incidence : u.Incidence
  isoI : (Lor.ofSlice a.c.gi).IsoEmb u.scene.g 40 (interior iCoords) u.scene.dawn u.seat.panel
  isoE : (Lor.ofSlice a.c.repaired).IsoEmb u.scene.g 40 (interior a.trim.phys) u.scene.dawn u.rear
  emission : Emission u.scene.g u.scene.R u.scene.a u.scene.γ
  record (K) : a.Kmax ≤ K → b.Kmax ≤ K →
    Law.EarlyRecord u.scene a.c u.seat.panel a.c.T 1 K

end

class API : Prop where
  ready {a beacon b} {u : Setup a beacon b} {f m} : u.Input f m → u.Ready f m

export API (ready)
end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
