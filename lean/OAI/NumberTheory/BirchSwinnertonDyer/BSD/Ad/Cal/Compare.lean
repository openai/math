module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Report
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.CompareProof

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

/-- The comparison theorem. See `Report`. -/
theorem canCompare : CanCompare := by
  exact canCompare_proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
