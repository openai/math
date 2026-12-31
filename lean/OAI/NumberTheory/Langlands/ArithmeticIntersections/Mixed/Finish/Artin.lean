module

public import OAI.NumberTheory.Langlands.ArtinWitness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DualNarrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.Base.HaveDual

/-!
# Artin closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

theorem haveArtinLabel : Base.HaveArtinLabel := by
  let := dualSpindleAPI
  let := haveSpindle
  let := Base.haveDual
  exact Mixed.haveArtinLabel

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
