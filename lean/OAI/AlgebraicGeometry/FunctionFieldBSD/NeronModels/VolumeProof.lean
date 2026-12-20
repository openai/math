module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.VolumeTransfer
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Fiber
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.BaseChange.Euler

/-!
# Volume transfer

For G a smooth group and H its Weil restriction along a cover,
the volumes for corresponding windows agree:

* Lie(H) identifies with pushforward Lie(G) by evaluating tangent vectors
  on test rings (points over dual numbers reducing to zero).
  Hence same cohomology on both sides; same Euler factor via card.
* Over each place v, the special-point count normalized by Lie volume
  transfers by definition to the (possibly nonreduced) fiber upstairs.
  This density factors over the places u|v; and over Artin local rings
  it's insensitive to passing to residue fields, since smooth coordinates at
  zero count kernel of reduction for both group and tangent.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

public instance : VolumeTransfer where
  eq {B C f s t} g {G H} _ _ w := by
    classical
    rw [Base.volume, Base.volume, w.volumeEuler]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (fun u => (g.mem_ends u).mp)]
    refine Finset.prod_congr rfl fun v hv => w.localVolume v _ fun u => ?_
    rw [Finset.mem_filter,g.mem_ends]
    exact and_iff_right_of_imp (fun e => e.symm ▸ hv)

end OAI.AlgebraicGeometry.FunctionFieldBSD
