module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIScore

/-!
# Edge estimates

Contracts for exterior shells (ADS Xray).
For the trilinear vertex with no correction we need an actual
gain on the exterior shells where the correction is turned off.
For quartic vertices a product estimate via angular regularity
suffices.

Also a wall estimate: smoothing the sign of a high-high-low
trilinear term, for certain low terms obeying the wall parity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years Action MeasureTheory

variable [Request] [Design] [Scene] [Pace]

/-- A neighborhood containing the support of the tile weight. -/
def Event.zone [Period] (e : Event) : Set ESU :=
  {z | cdist z e.center ≤ 0.000002 * e.tile.R}

namespace Edge

def Angular [Span] (i : HPane) (x : Hy RunField) : Prop :=
  Leak.Bw (N ^ 20) (P (mark i)) x

variable [Kit] [RawKit] [Mosaic]

class ExteriorAPI [Stage] : Prop where
  pair [Span] [GoodSpan] {i : HPane} {e : Hy Event}
      (he : Playing i e)
      (hex : Ev (¬ e.tile.Active e.k))
      {p q : Hy ℝ} (hpq : Ev (p ∈ allBands ∧ q ∈ allBands))
      {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y)
      (ha : Angular i x ∨ Angular i y) :
    lpNorm (fun z => ‖toFn (projectConn (band p x)) z‖ * fieldMag q (band q y) z)
      2 (cylVol.restrict e.zone) ≲[faint] P (mark i) * N ^ (-10 * nullGain)

  vertex [Span] [GoodSpan] {i : HPane} {e : Hy Event}
      (he : Playing i e)
      (hex : Ev (¬ e.tile.Active e.k))
      {p q : Hy ℝ} (hpq : Ev (p ∈ allBands ∧ q ∈ allBands ∧ e.k ≤ min p q))
      {x y z : Hy RunField} (hx : Tested i x) (hy : Tested i y) (hz : Tested i z)
      (ha : Angular i x ∨ Angular i y ∨ Angular i z) :
    ‖e.cube false (band e.k x) (band p y) (band q z)‖ ≲[faint] P (mark i) * N ^ (-10 * nullGain)

class WallAPI [Stage] : Prop where
  trim [Span] [GoodSpan] {i : HPane} {e : Hy Event}
      (he : Playing i e)
      (hedge : e.k ≲[faint] N ^ (2 * Cedge))
      {v : Hy RawField} (hv : TokenBound (k := e.k) v)
      (hvv : Ev (reflectState .wall v = v ∧ ∃ v₀, cut e.k v₀ = v))
      {p q : Hy ℝ} (hpq : Ev (p ∈ allBands ∧ q ∈ allBands ∧ e.k ≤ min p q))
      {x y : Hy RunField} (hx : Tested i x) (hy : Tested i y) :
    ‖e.cube false v (band p x) (band q y) - e.cube true v (band p x) (band q y)‖ ≲[faint]
      P (mark i) * N ^ (-10 * nullGain)

end Edge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
