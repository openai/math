module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchTarget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Attaching at the tangent station: stages

We come to a degeneracy in the expanding annulus. Here we do an exact
station splice rather than waiting for an actual launch. This isolates the
question of surviving the splice and threading the corridor out to Scri;
it can be addressed before we get to the actual horizon or crease.

* Setup: limiting cylinder-side information from calibration. At both
  ends there is an exactly periodic metric.
* Lyric: path of periodic metrics between the ends, split off the degenerate
  end. Run in slow motion. In the C case, includes marker positions.
* Vessel: the rolled-out, singular-end-spliced spacetime section. Still
  written as a Cartesian physical fabric on all of X. In A, carries an
  exact horizon graph with it. In C, uses a spacelike stop and a number
  of additional communication tests (not part of this file).

Our vessel sequences are arranged so that:
* final scale and phase are already used; the tangent station is exact
  through the launch and fold core, before departure toward the outer end;
* at growing scales they return to the anchor. This return lets us
  apply quiet cap stability at both lids.

References: in particular Ak3, Id.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Cyl
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Tangent station `g` (in addition to its chamber presentations in
`BaseStation`), the anchor, and corridor specifications.
Period in dyadic units. -/
class Setup where
  z : Cal.Zone
  p : ℕ
  g : Fabric
  anchor : Cal.Root

abbrev Setup.θ [Setup] := Setup.z.θ
abbrev Setup.P [Setup] := shift Setup.p

/-- The graph-tracking branch. -/
class RoundCase [Setup] : Prop where
  branch : Setup.z.crease = false

/-- The crease branch. -/
class CreaseCase [Setup] : Prop where
  branch : Setup.z.crease = true

/-- Exact seating in chamber metrics (note physical scaling). -/
class Seated [Setup] [BaseStation] : Prop where
  period : BaseStation.P = Setup.P
  gi : BaseStation.gi = Coord.pullback ofI (met Setup.g)
  ge (u : V 4) : rad (sp u) ∈ Icc 0.12 0.20 →
    BaseStation.ge u = Coord.pullback ofE (met Setup.g) u

/-- Path times zero through one go from tangent to anchor.
`slope` is a one-sided derivative at zero (for the fabric component). -/
class Lyric where
  curve : ℝ → Cal.Root
  slope : Fabric

abbrev Lyric.g [Lyric] (u : ℝ) := (Lyric.curve u).g
abbrev Lyric.y [Lyric] (u : ℝ) := (Lyric.curve u).y

/-- A candidate for lid attachment. `H`: boundary in E used to state
vacuum coverage (through radius `L`). `c`: outer scale relative to
the unit of the anchor. -/
structure Vessel where
  g : Fabric
  H : RadGraph
  c : ℝ
  L : ℝ

abbrev vesselOrder [Target] : ℕ := Target.r + 40000

/-- Wider stop for Deck use in C: later we want to allow a small
positive margin even through the stop. -/
def wide : ℝ := 0.188

structure Vessel.Ready [Target] [Setup] [ECore] (v : Vessel) : Prop where
  base : Base v.g
  cd {x} : x ∈ X → ContDiffAt ℝ vesselOrder (met v.g) x
  reg : v.H.Reg vesselOrder univ
  bound {t x} : rad x = 1 → v.H.r (t, x) ∈ Ioc 0.136 wide
  vac {u} : v.H.gap u ≤ 0 → rad (ofE u) ≤ v.L →
    ∀ᶠ x in 𝓝 (ofE u), Coord.ricci (met v.g) x = 0
  core {x} : x ∈ X → rad x ≤ Real.exp 100 → v.g x = Setup.g x
  null : Setup.z.crease = false → ∀ u, v.H.gap u = 0 →
    let b := Coord.gradUp (ge v.g) (-v.H.gap) u
    0 < b 0 ∧ bil (ge v.g u) b b = 0
  top : Setup.z.crease = false → ∀ x, rad x = 1 → v.H.r (0, x) = ECore.Γ.r (0, x)
  below : Setup.z.crease = false → ∀ t x, rad x = 1 → v.H.r (t, x) < 0.183
  stop : Setup.z.crease = true → ∀ z, v.H.r z = wide

/-- Return of a vessel sequence to the anchor. -/
structure Sends [Target] [Setup] (w : ℕ → Vessel) : Prop where
  scale : Tendsto (fun j => (w j).c) atTop atTop
  ratio : Tendsto (fun j => (w j).L / (w j).c) atTop atTop
  conv : TendsCOn vesselOrder atTop (fun j x => met (w j).g ((w j).c • x))
    (met Setup.anchor.g) X

/-- In A we also ask for return to an anchor horizon. -/
def SendsH [Target] (w : ℕ → Vessel) (H : RadGraph) : Prop :=
  TendsCOn vesselOrder atTop
    (fun j z => (w j).H.r (z.1 + Real.log (w j).c, angle z.2))
    (fun z => H.r (z.1, angle z.2))
    {z : ℝ × V 3 | rad z.2 = 1}

/-- Final pick for the deck. -/
class Ship where
  v : Vessel

class ShipOK [Target] [Setup] [ECore] [Ship] : Prop where
  ready : Vessel.Ready Ship.v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
