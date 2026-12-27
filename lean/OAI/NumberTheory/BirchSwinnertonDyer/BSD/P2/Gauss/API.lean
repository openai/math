module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.AdapterDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Forward

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open Flat

variable {d K : Type} [Fintype d] [Field K] [CharZero K]

/-- Geometric functional from restriction to an axis, as needed for
H → P2. For its reversal see
[`axisVal_reversed`](AdapterDefs.lean). -/
theorem axisVal_geometric (v : H.Axis) (p : TF (H.Space H.Base d) K)
    (hd : p.Realizes) (ht : p.Triv) (hh : p.Homogeneous H.Space.dilate) :
    Geometric (axisVal v p) := by
  exact axisVal_geometric_impl v p hd ht hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
