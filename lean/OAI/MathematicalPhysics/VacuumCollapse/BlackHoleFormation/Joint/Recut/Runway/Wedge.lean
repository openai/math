module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Bands

/-!
# Wedge contract in the far chart

Starts for disjoint angular bands. In the placement of the far
tile we'll require the starts to be retained, stably black; running
outward (`t` decreasing) at fixed positive `Y = ε` keeps the bands in
the retained set. There's no quantitative margin here, except on
disk radii. To accumulate large area we need the disk radii
comparable to `ε` with a lower constant independent of the number of
bands. The margins around those sets are two open sets, `room` for
retention and `base` for black. Same bands and margins on all runs,
with conclusions only locally uniform on those open sets.

Also require retention of the early end: the physical strip,
including gate, at sufficiently negative optical times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology

structure Wedge (N : ℕ) extends Bands N where
  b : Bool
  ε : ℝ
  room : Set (V 4)
  base : Set (V 4)

namespace Wedge

variable {N : ℕ} (w : Wedge N)

def start (p : V 3) : V 4 := Far.stereo w.b (tx w.ε p)

/-- `T`: early threshold in the physical far strip.
`last`: final optical label of tile.
`c`: factor for angular radii.
-/
structure Ok (G last T c : ℝ) : Prop extends w.toBands.Ok where
  scale : w.ε ∈ Ioo 0 G
  radius : w.r = c * w.ε
  bound (i) : ∀ a ∈ w.disk i, ‖a‖ ≤ 2
  starts (i) : w.t i ∈ Ico T last
  out : MapsTo w.start w.domain w.room
  marks : MapsTo w.start w.marks w.base
  base : w.base ⊆ w.room
  inside : ∀ p ∈ w.room, sp p ≠ 0 ∧ p 0 ∈ Ioo 0 G ∧ Far.t p < last
  isOpen_room : IsOpen w.room
  isOpen_base : IsOpen w.base

end Wedge

/-- Planned wedge configurations for each requested number of bands. -/
class Wedges where
  T : ℝ
  c : ℝ
  wedge (N : ℕ) : Wedge N

namespace Wedges

variable [Wedges]

structure Ok (G last : ℝ) : Prop where
  early : T < last
  pos : 0 < c
  ok (N) : (wedge N).Ok G last T c

/-- Realization along a sequence of placements. Arguments are preimages in far
coordinates of retained and marked-black sets, respectively. -/
structure Realized (G last : ℝ) (retained black : ℕ → Set (V 4)) : Prop
    extends Ok G last where
  tail : ∀ᶠ n in atTop, ∀ p : V 4, sp p ≠ 0 → p 0 ∈ Ioc 0 G →
    Far.t p < T → p ∈ retained n
  room (N) : ∀ p ∈ (wedge N).room, ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∈ retained q.1
  base (N) : ∀ p ∈ (wedge N).base, ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∈ black q.1

end Wedges

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
