module

public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI
import OAI.NumberTheory.Langlands.EN.LiftUltraProof
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.Stage.RulerClosure
import OAI.NumberTheory.Langlands.LMS.Stage.StageUltraClosure
import OAI.NumberTheory.Langlands.Rack.LimitProof
import OAI.NumberTheory.Langlands.Row.RowUltraClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure

/-!
# Closure: Gaussian lifts through entropy ultralimits
-/

namespace OAI.NumberTheory.Langlands.EN

public theorem liftUltraAPI : LiftUltraAPI := by
  let := LMS.jTheory.{0}
  let := LMS.haveHeight.{0,0}
  let := LMS.Stage.haveRuler.{0,0}
  let := LMS.Stage.haveUltra.{0,0}
  let := Rack.limitAPI
  let := Row.limitTheory.{0}
  let := EN.ultraResults
  exact liftUltraProof

end OAI.NumberTheory.Langlands.EN
