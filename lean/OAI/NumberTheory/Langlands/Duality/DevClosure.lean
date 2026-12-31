module

public import OAI.NumberTheory.Langlands.Duality.ProjectiveDevissage.EulerAPI
import OAI.NumberTheory.Langlands.ProjectiveDevissage
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-! Closing projective devissage. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

public theorem projectiveDevissage : ProjectiveDevissage where
  vanish := by
    intro p _ G _ _ δ
    exact devissage_of
      (fun X Y => (X.semisimple_of_finite.iso_iff_char_eq Y.semisimple_of_finite).mpr)
      (fun _ _ _ W => FRep.SES.rTensor W)


end OAI.NumberTheory.Langlands.Duality
