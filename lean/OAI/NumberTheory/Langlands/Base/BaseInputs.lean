module

public import OAI.NumberTheory.Langlands.LevelHeight
public import OAI.NumberTheory.Langlands.FormComplete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

public theorem heightInputs (B : Base) [B.Valid] :
    B.heightScalar.Valid ∧ B.R.NeutralTensor ∧ Arith.Ambient B.R ∧ B.R.FormComplete := by
  let := Arith.HaveTiltTrick.proved
  let := BaseFormCompleteAPI.proved
  exact ⟨B.heightScalar_valid, inferInstance, inferInstance, B.formComplete⟩

end OAI.NumberTheory.Langlands.Base
