module

public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Representatives

/-! # Nominal solver clock -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Filter
open Analysis.AsymptoticField

/-- Clock for the nominal solver interval, from the hand-off at the end of
the preparation chamber through slot end. -/
class ReelClock [Scale] where
  ent : 𝓡
  fin : 𝓡
  a : RepresentativeSequence ℝ
  b : RepresentativeSequence ℝ

namespace ReelClock
variable [Scale] [ReelClock]

abbrev span := Icc ent fin

class OK : Prop where
  represents_a : Represents a ent
  represents_b : Represents b fin
  pos : 0 < ent
  lt : ent < fin
  short : fin < 2

lemma OK.times [OK] : Ev i, 0 < a i ∧ a i < b i ∧ b i < 2 :=
  (Represents.zero.lt represents_a pos).and
    ((represents_a.lt represents_b lt).and (represents_b.lt (Represents.ofNat 2) short))

end ReelClock

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
