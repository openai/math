module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.AVHodge

/-!
# Local Hodge properties of abelian varieties

These results are supplied by the crystalline calculation (see Crystal).
Note our convention: Vp is homology; Hodge weights measure poles.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open Hodge

variable {p : Nat.Primes} (K : Base p) (A : AV K)

/-- The rational Tate module is potentially semistable. -/
theorem isPotST : IsPotST K (A.VpRep p) := by
  exact Crystal.av_isPotST K A

/-- The rational Tate module is de Rham. -/
theorem isDR : IsDR K (A.VpRep p) := by
  exact Crystal.av_isDR K A

/-- Hodge filtration concentrated in degrees -1 and 0. -/
theorem weights : Weights K (A.VpRep p) 0 1 := by
  exact Crystal.av_weights K A

/-- Dimension of tangent space (weight 1 multiplicity). -/
theorem finrank_tangent :
    Module.finrank K (Tangent K (A.VpRep p)) = A.dim := by
  exact Crystal.av_finrank_tangent K A

variable {A} in
/-- For good reduction the representation is crystalline. -/
theorem Good.isCris (h : A.Good) : IsCris K (A.VpRep p) := by
  exact Crystal.av_isCris K A h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
