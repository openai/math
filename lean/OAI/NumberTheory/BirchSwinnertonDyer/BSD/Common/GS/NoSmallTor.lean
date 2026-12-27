module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.PadicLogImpl

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open scoped Analytic

variable {F L : Type} [NontriviallyNormedField F] [LocalFld F]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]

/-- An open subgroup without torsion, e.g. on `Cp` points. -/
theorem GS.no_small_torsion (G : GS F) [G.IsSemiAV]
    (f : F →+* L) (hf : Isometry f) :
    ∃ H : AddSubgroup ((G.bc f).pts L), IsOpen (H : Set ((G.bc f).pts L)) ∧ Module.IsTorsionFree ℤ H := by
  exact Neron.Impl.no_small_torsion G f hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
