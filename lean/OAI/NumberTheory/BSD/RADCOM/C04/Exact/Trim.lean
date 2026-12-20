module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Lift
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs

/-! # Restriction-category transport through trimming -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Strong

variable [RFTransport] {W V : Coh} [W.Here] [V.Here] [W.Dense] [W.Trimmed]
    (F : W.Strong V) [F.Here] [F.Trim] (P : GoodSet) [W.RRegular P] [V.RRegular P]

theorem trim_rf_surjective : Function.Surjective (F.rf P).ob :=
  F.rf_surjective P (fun _ _ => Trim.surj _)

instance : (F.rf P).IsEquiv :=
  F.rf_equiv P (fun _ _ => Trim.surj _)

end OAI.NumberTheory.BSD.RADCOM.Coh.Strong
