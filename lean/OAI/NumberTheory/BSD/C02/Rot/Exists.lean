module

public import OAI.NumberTheory.BSD.C02.Rot.Prices

/-! Interface: existence of invariant PF systems. -/

public section
namespace OAI.NumberTheory.BSD.C02.Rot

class InvariantPF : Prop where
  exists_pf (F : NF) : Nonempty (PF F)

end OAI.NumberTheory.BSD.C02.Rot
