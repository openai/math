module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core.Seat

/-!
# Cell bridges

A `Splice` stacks two cells into the cell for the external tensor.
A `Widen` grows a cell into the cell for an enlarged support.
These comparisons are natural for vertical movements
(increases, restrictions, tail maps), and bright (also compare
the shades of paired readings, by isomorphisms that lift both ways).

See `Short.Core.Sensor` for the main naturality argument: point detection
and zones, applied one atom at a time on sensed slots.
`Short.Core.Seat` builds the comparison at each vertex, checks brightness
(using `P4.SeatPort` on the dry words, the Wash square being included
in the sensor argument), then assembles by strict reindex compatibility.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open P2 Log

variable {α I : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {v : N.Fabric Unit} {w : N.Fabric I}

theorem Splice.exists_outer (d : Foyer Y A D)
    (hv : Ready C Y v) (hw : Ready C A w)
    (ho : Ready C D (v.outer w)) :
    Nonempty (Splice d hv hw ho) := by
  exact BSD.P4.Short.Core.Splice.exists_outer d hv hw ho

theorem Widen.exists_reaxis (d : Retreat A B)
    (hw : Ready C A w)
    (hu : Ready C B (w.reaxis (.refl I))) :
    Nonempty (Widen d hw hu w.old_keys) := by
  exact BSD.P4.Short.Core.Widen.exists_reaxis d hw hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
