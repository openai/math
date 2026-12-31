module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Regularity transports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open ArithmeticIntersections Arith

lemma regularity (B : Base) [B.Regular] (R : Arith) (m : Map B.R R) :
    (B.push m).Regular where
  coprime F _ _ h :=
    (m.coprime_iff rfl rfl).mpr (Base.Regular.coprime F h)
  weight F v := Base.Regular.weight (B := B) F v
  under h v t ht :=
    Form.reframe_mono (m.form_mono (Base.Regular.under h v t ht)) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
