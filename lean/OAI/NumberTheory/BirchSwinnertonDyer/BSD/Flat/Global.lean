module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.GlobalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Mesh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

/-- Euclidean flat satisfying the global height condition. -/
theorem exists_flat_global (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧
      (∀ z, F.Invariant (fun x => x + z)) ∧ F.Homogeneous (fun t x => t • x) ∧
      F.GlobalCondition := by
  exact Lift.flat_global Dim.final_hasFlat E K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
