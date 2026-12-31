module

public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsProof
import OAI.NumberTheory.Langlands.LFieldLocal
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.PNT.Disc

/-! Closure. Dependent on `OAI.NumberTheory.Langlands.PNT.Disc`. -/

namespace OAI.ArithmeticGeometry.Langlands.ZpMatRep

open NumberTheory.Langlands

public theorem redBounds : RedBounds := by
  let := PNT.discBound
  let := PNT.awayDiscBound
  exact RedBoundsProof.proved GField.unram_iff fun K =>
    FinPlace.almost_every_unram (algebraMap ℚ K)

end OAI.ArithmeticGeometry.Langlands.ZpMatRep
