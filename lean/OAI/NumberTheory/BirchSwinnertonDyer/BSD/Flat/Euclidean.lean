module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Mesh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.DimFinal

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

/-- Euclidean flat satisfying the height condition. -/
theorem exists_flat_height (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧ F.HeightCondition := by
  exact Lift.flat_height Dim.final_hasFlat E K

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
