module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.EReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs

/-!
# Alignment of the chamber records

In particular:
* On stationary annular shells we use the extension convention
  of `Cyl.station` (agreement radius range 0.114–0.202).
* We recover pin tangency and the pin source in the extended
  metric.
* In the smooth-horizon case, `Γ` uses the canonical radial graph
  `extGraph` of the edge (raw metric).
* There is some small clearance; we don't specify how it depends
  on the choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open Merger Set World
open BaseStation (P)
open ECore

structure Stamp [bs : BaseStation] [Issue] [BiGauge] [ECore] [PinChoice]
    (crease : Bool) (env : Env) (s : Shell) (i e : Ha.Setup)
    (u v : ℕ → Ground (EAlg.Ten ℝ)) : Prop where
  base : bs = Cyl.station s.p s.g
  cage : PinChoice.K = env.K
  cageC : crease = true → env.K = World.annulus
  pin : ∃ ep : Bichar.Phase,
    Pin.Tangency s.e P env.K ep ∧
    Pin.Tangency BaseStation.e P env.K ep ∧
    (∀ t, src t = (Bichar.pRay s.e 0 ep t).1) ∧
    ∀ t, src t = (Bichar.pRay BaseStation.e 0 ep t).1
  graph : crease = false → Γ = (Geometry.edge s.e rim stop).extGraph
  small : clearance ≤ 0.0001
  setup : Geometry.Setup BaseStation.e 0.114 0.202
  radial : ∀ r ∈ Icc 0.114 0.14 ∪ Icc 0.182 0.202, Geometry.Radial BaseStation.e r
  gaugeI : BiGauge.i = i.localS.uncurry
  gaugeE : BiGauge.e = e.localS.uncurry
  quiet : ∀ p : V 4, rim ≤ rad (sp p) → Γ.gap p ≤ 3 * clearance →
    p ∉ e.senders ∧ PDE.Ein.C BiGauge.e BaseStation.ge p = 0
  issueI : ∀ n p, Issue.i n p = EAlg.Reduced.decode ((u n).uncurry p)
  issueE : ∀ n (p : V 4), rad (sp p) ∈ Icc 0.124 0.19 →
    Issue.e n p = EAlg.Reduced.decode ((v n).uncurry p)
  pinned : env.pinned = true

open Ultra Stab

class ESeal [Fork] [Device] [Program] [Bench] [Stock] [Scope] [Venue]
    [CPU.Annual] [CoreSeed] [ELog] : Prop where
  ev : Ev (fun [UIdx] =>
    @Stamp ELog.base ELog.issue ELog.gauge ELog.core ELog.pin
      Fork.crease CoreSeed.env (Venue.site working).shell
      (Scope.scene working).setup (Scope.east working)
      (fun n => Scope.u (CPU.ticket (Param.cal.label n)))
      (fun n => Scope.v (CPU.ticket (Param.cal.label n))))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
