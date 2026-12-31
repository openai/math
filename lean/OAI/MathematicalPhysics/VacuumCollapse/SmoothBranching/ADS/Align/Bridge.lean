module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate

/-!
# Gauge for launch in the yard

Contracts for aligning the launch backgrounds to the yard.
We use `Canvas.Gauge` between charts in polar (Cartesian exponential)
coordinates, with clocks pointing to past throughout.

* The event lies at the spatial origin in the laboratory with timestamp
  `labLaunch`, corresponding to the offset point at the center of the yard.
* A `Bridge` relates the portrait comparison metric (before alignment)
  to the laboratory metric. `PortraitBridgeAPI`: this holds in the
  exterior construction.
* `Stands` gives the gauge from yard to the actual launch backgrounds.
  In particular the arena comparison metric, expressed on the yard,
  is close to the yard metric. Its centered cone corresponds closely
  (on the launch scale) to the yard's straight cones with offset.
  See `StandsAPI` for precise statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Canvas Launch WGeo Wave
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- The event in the yard (same in polar or stereo coordinates). -/
def offset [Request] [Design] [Moment] : V 4 := tx (m * Years.N) 0

def labLaunch [Request] [Design] [Scene] [Yard] [UIdx] : ℝ :=
  Yard.psi offset 0

class LabLaunchAPI [Request] [Design] [Scene] [Yard] : Prop where
  small : labLaunch ≺ M ^ (0.44 : ℝ)

structure Bridge [Request] [Design] [Scene] [Portraits] [Puffer] [Yard]
    (b : Hy Gauge) : Prop where
  fill_flip :
    Ev (∀ p ∈ Canvas.tube 0.4, pull (portrait.fill (Yard.flip p)) (-eta 4) = portrait.fill p)
  b_small : Gauge.Small .base (M ^ (0.42 : ℝ)) b (Canvas.tube 0.4)
  b_flip :
    Ev (∀ p ∈ Canvas.tube 0.4,
      b.map (Yard.flip p) = Yard.flip (b.map p) ∧ b.scale (Yard.flip p) = b.scale p)
  b_diff {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.4) →
    AllJetAt bM m (b.act (Yard.polar Yard.past) - portrait.fill) p
  b_mark :
    Ev (∀ p ∈ Canvas.tube 0.4, rad (sp p) = π / 2 →
      b.scale p = 1 ∧ Yard.labMark (Yard.toDisk (b.map p)) = Portraits.twist.mark p)
  event : Ev (b.map 0 = tx labLaunch 0)

class PortraitBridgeAPI [Request] [Design] [Scene] [Portraits] [Puffer] [Yard] : Prop where
  bridge : ∃ b : Hy Gauge, Bridge b

class Stands [Request] [Design] [Scene] where
  /-- Yard onto launch background (used for short times). -/
  stand : Hy Gauge

export Stands (stand)

def standsTube [Request] [Design] [Moment] : Set (V 4) := Canvas.tube (10^4 * r0)

class StandsAPI [Request] [Design] [Scene] [Arenas] [Puffer] [Yard] [Stands] : Prop where
  small : Gauge.Small .base (M ^ (0.4 : ℝ)) stand standsTube
  event : Ev (stand.map offset = 0)
  mark :
    Ev (∀ p ∈ standsTube, rad (sp p) = π / 2 →
      Canvas.mark 1 (stand.map p) = Yard.mark (Yard.toDisk p))
  /-- Wall normalization at the target suffices for inducing
  the exact yard tangential metric here. -/
  induces :
    Ev (∀ p ∈ standsTube, rad (sp p) = π / 2 →
      ∀ g : V 4 → Mat 4 4, Normalized g (stand.map p) →
        ∀ v w : V 4, sp p ⬝ᵥ sp v = 0 → sp p ⬝ᵥ sp w = 0 →
          bil (stand.act g p) v w = bil (Yard.polar Yard.g p) v w)
  flip :
    Ev (∀ p ∈ standsTube,
      pull (stand.act arena.fill (Yard.flip p)) (-eta 4) = stand.act arena.fill p)
  diff {p : Hy (V 4)} : Ev (p ∈ standsTube) →
    AllJetAt bM m (stand.act arena.fill - Yard.polar Yard.g) p
  /-- Retarded coordinate on straight offset rays. -/
  offset_cost {x : Hy (V 3)} :
    Ev (r0 / 100 ≤ rad x ∧ rad x ≤ 100 * r0) →
    AllJetAt bM m (fun y => Launch.u (stand.map (offset + tx (rad y) y))) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
