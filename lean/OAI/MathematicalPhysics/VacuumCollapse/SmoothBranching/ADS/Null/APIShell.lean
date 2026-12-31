module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalAtlas

/-!
# Shells for the critical estimates

For each exchange frequency `k` we will have a spacetime partition
of unity into small pieces of shells, as in ADS on "Source patches".
This file gives the conventions.

A **tile** `e` is such a piece. It has:

* `G`: a tag estimating `P`
* `R`: shell radius, comparable to the distance to the nearest
  marked event plus the minimum radius `floorRadius`
* a center and a chart
* a weight: the product of a bump and a scalar factor.

Duration dependence (via choice of `P`) is confined to the scalar
factors. The tag `G` is only used to estimate `P` when that factor
is nonzero.

The actual partition includes each tile once in its given location
and once reflected across the wall. In particular, to cover small
shells about both poles we need only use tiles in one hemisphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Years

structure Tile where
  center : ESU
  chart : RM.Patch
  R : ℝ
  G : ℝ
  bump : ESU → ℝ
  factor : ℝ → ℝ
  serial : ℕ

def Tile.weight [Horizon] (e : Tile) (x : ESU) : ℝ :=
  e.factor tT * e.bump x

variable [Request] [Design]

class Mosaic [scene : Scene] where
  tiles [UIdx] : ℝ → Finset Tile

export Mosaic (tiles)

variable [Moment]

def floorRadius (G k : ℝ) : ℝ :=
  max (N/G) (min 1 (N^thicken / k))

namespace Tile

/-- Make quadratic corrections with source at this tile. -/
def Active (e : Tile) (k : ℝ) : Prop :=
  e.G * e.R ≤ N^Bcore ∨ k * e.R ≤ N^Cedge

/-- Shape requirements at exchange frequency `k`. -/
structure Shape (e : Tile) (k : ℝ) : Prop where
  G_lo : m ^ (-gam/2) ≤ e.G
  G_hi : e.G ≤ m ^ (-1.5 : ℝ)
  pos : 0 < e.R
  hi : e.R ≤ 1
  lo : floorRadius e.G k ≤ e.R
  width : Leak.width e.center ≤ 4 * e.R
  annulus : e.R ≤ 4 * floorRadius e.G k ∨ e.R ≤ 10 * Leak.width e.center
  chart (x : ESU) : cdist x e.center ≤ 0.001 →
    e.chart.valid x ∧ ‖e.chart.focus x‖ ≤ 0.1
  pole : e.R ≤ 0.01 → 1/2 ≤ S3.z e.center.2
  bump_per : Per e.bump
  bump_bounds (x : ESU) : 0 ≤ e.bump x ∧ e.bump x ≤ 1
  supp (x : ESU) : e.bump x ≠ 0 → cdist x e.center ≤ 0.000001 * e.R
  factor_cont : Continuous e.factor
  factor_bounds (s : ℝ) : 0 ≤ e.factor s ∧ e.factor s ≤ 1

end Tile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
