module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Raiment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Music
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrior.Prior
import OAI.NumberTheory.Langlands.FundamentalCurve.WindowCore.WindowClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Raising.RaiseClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve

public theorem Raiment.proved [GenericKit.{0}] : Raiment := by
  exact @Trio.raiment _ HavePrior.proved WindowCore.proved HaveAtlas.proved
    (@Raising.proved)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
