module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Seed
import OAI.NumberTheory.Langlands.Base.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI.RichClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI.ProvisionClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections Arith

public theorem SeedLaw.proved : SeedLaw := by
  let := Base.HaveDual.proved
  let := RichAPI.proved
  let := ProvisionAPI.proved
  constructor
  · intro B _ _
    have := richBase B
    constructor
    intro r hr
    obtain ⟨X,h⟩ := AllLengths.exists_len (C := B.R.N) r hr
    exact ⟨X.op,h⟩
  · intro B _ _
    apply seed_op _ B
    intro D _ _
    have := richBase D
    exact Rich.hasSeed _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
