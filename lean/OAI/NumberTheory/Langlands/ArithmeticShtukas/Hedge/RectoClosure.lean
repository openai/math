module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Recto
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.RectoProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.TurningClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond.ImprintClosure
import OAI.NumberTheory.Langlands.Base.HaveDual

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open Workshop SatakeEq

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] {s : Set Display}

public theorem bonded (c : DeterminantCharge s) :
    BondedCharge s := by
  exact bonded_of @Bond.imprint c

public theorem recto (c : DeterminantCharge s) :
    DeterminantCharge (Recto s) := by
  exact @recto_of _ s Base.haveDual @exists_bond (@bonded _ s c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
