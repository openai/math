module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Welcome
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalFinale
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFoot

/-!
# The early region

Definition of the auxiliary spacetime from the early pieces and the Kerr deck.
The old hearth (including the core) and beacon (emitters) are fixed across
the late pulse family. Even though the ambient manifold may change across
this family, the chart placements let us speak about all pieces, curvature
bounds and observations unambiguously in one ambient space. At fixed
parameters everything is done on this one manifold.

Three stages of trimming:

* Keep any convenient open margins getting X.
* Keep positive region with future infinity attached, minus wall. This is
  the scene ('auxiliary spacetime'); can run beyond Cauchy horizons.
* Resect E to E0 (in this file); L to exclude causal future of cap (Retain file).
  The physical part of this last spacetime will embed in the maximal development.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter SmoothBranching.Glue SmoothBranching.World Pulse
open scoped Topology ContDiff Matrix

structure Setup (a : Hearth) (beacon : Law.Beacon) (b : Pulse.Ferry) where
  X : Tab
  seat : Seat X
  foot : b.Foot X

namespace Setup
open SmoothBranching
variable {a : Hearth} {beacon : Law.Beacon} {b : Pulse.Ferry} (u : Setup a beacon b)

/-- Pre-edge, with the edge itself and both infinities. -/
def early := u.seat.K a ∪ u.foot.S

def minus := u.seat.minus a u.foot.pp

def rear := u.seat.panel ∘ switch

def horizonE (a : Hearth) := {q ∈ eCoords | a.c.h.gap q = 0}
def horizonF (a : Hearth) := {q ∈ a.b.late.K | a.b.h q = 0}

def edge := (u.rear '' horizonE a ∪ u.seat.future '' horizonF a) ∪ u.foot.CH
def face := u.foot.ff '' Ferry.face
def physical := {x | 0 < u.X.Ω x}
def wall := u.foot.ff '' {z ∈ Ferry.deck | Kerr.x z = wallX}
def kept := (u.physical ∪ u.face) \ (u.wall ∪ u.minus)

def scene : Scene where
  N := u.X.N
  h := u.X.h
  g := u.X.g
  Ω := u.X.Ω
  E := u.kept \ {p ∈ u.foot.D | 0 < u.foot.t p}
  L := u.kept ∩ u.foot.D
  E0 := (u.early \ u.minus) \ u.edge
  γ i := tangentMap (flat 4) u.X.N u.seat.panel ∘ beacon.γ i
  a := beacon.a

def deck (m : V 4 → Mat 4 4) : Deck u.scene :=
  Finale.deck u.scene b.R m b.hF u.foot.ff.symm b.f

/-- Placement through the regular edge. For using it:
the physical part of E0 goes into the retained spacetime via
Scene.D_early (and Scene.E0D).
-/
structure Incidence : Prop where
  eq_edge : u.scene.CH = u.edge
  eq_front : u.scene.CH ∩ u.scene.G = u.foot.ff '' b.topCH
  reach_front : ∀ x ∈ u.scene.CH, ∃ y ∈ u.scene.CH ∩ u.scene.G,
    u.X.h.Causal u.scene.A x y

  roomE : MapsTo u.seat.panel a.room ((u.scene.E \ u.scene.L) ∩ u.scene.W)
  chamber {q} : q ∈ a.trim.ann → (u.rear q ∈ u.scene.E0 ↔ a.c.h.gap q < 0)

  futureE : MapsTo u.seat.future a.b.late.K ((u.scene.E \ u.scene.L) ∩ u.scene.W)
  future {q} : q ∈ a.b.late.K → (u.seat.future q ∈ u.scene.E0 ↔ a.b.h q < 0)

  pulseE {q} : q ∈ b.earlyP → 0 < Kerr.x q → u.foot.pp q ∈ u.scene.E ∩ u.scene.W
  pulse {q} : q ∈ b.earlyP → 0 < Kerr.x q → (u.foot.pp q ∈ u.scene.E0 ↔ 0 < b.lag q)
  at_top {q} : q ∈ b.earlyP → 0 < Kerr.x q → (u.foot.pp q ∈ u.scene.L ↔ b.toF q ∈ b.top)

end Setup

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
