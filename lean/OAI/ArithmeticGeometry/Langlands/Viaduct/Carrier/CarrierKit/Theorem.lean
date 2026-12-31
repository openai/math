module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.ExperimentTheorem

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open FundamentalCurve

class CarrierKit : Prop where
  prices {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] {c : Camera} (E : Exhibit T c)
    [B.R.wires.Complete] [E.N.L.Complete]
    [B.R.wires.Independent] [E.N.L.Independent] :
    E.J.Test B.D.sub.incl E.law ∧ E.J.swap.Test E.clow E.law ∧
    Sums B.D.sub.incl ∧ Sums E.clow

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
