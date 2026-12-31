module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIShell

/-!
# Partition estimates

Contract for a tiling by shells for every exchange frequency `k`.
The partition property with the reflected tiles included,
shape and regularity, counts, and agreement of charts on small shells.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Years
open scoped ContDiff

variable [Request] [Design] [Scene] [Pace] [Mosaic]

class MosaicOK : Prop where
  shape : Ev (∀ k : ℝ, 1 ≤ k → ∀ e ∈ tiles k, e.Shape k ∧ Cm ESU ∞ e.bump)

  bump {k : Hy ℝ} {e : Hy Tile} (hk : Ev (1 ≤ k)) (he : Ev (e ∈ tiles k))
      (w : List (Fin 4)) (x : Hy ESU) :
    e.R ^ w.length * Ederivs w e.bump x ≲ 1

  count : Ev (∀ k : ℝ, 1 ≤ k → ↑(tiles k).card ≤ Yperiod * d⁻¹)

  local_count : Ev (∀ k : ℝ, 1 ≤ k → ∀ t : ℝ,
    ↑((tiles k).filter fun e => arc e.center.1 t ≤ d ^ (-4 : ℝ)).card ≤ d ^ (-5 : ℝ))

  gear [Span] [GoodSpan] {k : Hy ℝ} {e : Hy Tile}
      (hk : Ev (1 ≤ k)) (he : Ev (e ∈ tiles k))
      (hne : Ev (e.factor tT ≠ 0)) :
    e.G ≐ P e.center.1

  chart : Ev (∀ k k' : ℝ, 1 ≤ k → 1 ≤ k' →
    ∀ e ∈ tiles k, ∀ e' ∈ tiles k',
    e.R ≤ 0.001 → e'.R ≤ 0.001 → cdist e.center e'.center ≤ 0.001 → e.chart = e'.chart)

  partition [Span] [GoodSpan] : Ev (∀ k : ℝ, 1 ≤ k → ∀ x : ESU,
    ∑ e ∈ tiles k, (e.weight x + e.weight (ESU.mirror x)) = 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
