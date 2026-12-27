module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.LiftDefs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BridgeFinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Close

/-! Existence of arbitrarily high dimensional modular flats. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

theorem final_hasFlat (n : ℕ) : HasFlat (EuclideanSpace ℝ (Fin n)) ℚ := by
  exact dim_induction dim_saving n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
