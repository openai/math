module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.SectionSection

/-!
# Marker geometry

The host section is good over the bin slab. Work in the `Inner` patch,
a power collar of the marker position. Here `Link` is a section Landing
tied to an actual tile and using the bin's preferred normalization.
See `Marker` for use with entry and exit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin

set_option autoImplicit false

public section
noncomputable section

open Ep (K)
open Seam

variable [Epoch] {R : Region}

/-- Power-near the representative marker in optical *spacetime*. -/
@[expose] def Inner (b : ℋ (Bin R)) (x : ℋ (X 4)) : Prop :=
  ¬ K.Lo 0 (x - (b.spot b.rep).x)

/-- Tile center in frequency normalization of this bin. -/
@[expose] def normZ [Cur] (b : Bin R) (i : R.Tile) : Ray.Phase 3 :=
  Ray.dil b.M⁻¹ (R.grid.phase i)

/-- Leg between tile i at seam s, and a section (e.g., one of the two
fixed buffer sections). Normalized spot data. -/
structure Link (c : Clock) (b : ℋ (Bin R)) (s : ℋ ℝ)
    (i : ℋ R.Tile) (x : ℋ (X 4)) (ξ : ℋ (X 3)) : Prop where
  landing : Landing K (b.slab c.d) b.deck.host s (b.normZ i) x ξ
  inner : Inner b x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin
