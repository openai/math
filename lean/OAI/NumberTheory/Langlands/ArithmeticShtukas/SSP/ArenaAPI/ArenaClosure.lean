module

public import OAI.NumberTheory.Langlands.Arena
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.ArenaProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Bid.Award
import OAI.Logic.Langlands.Deliver
import OAI.NumberTheory.Langlands.LatticeModifications.Pins.BannerAPI.BannerClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.LawAPI.Closure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open LatticeModifications

theorem ArenaAPI.proved : ArenaAPI := by
  let := Pins.BannerAPI.proved
  let := Stock.stepLaw
  let := Retrolaw.LawAPI.proved
  let := Bid.award
  let := HasWireExtensions.proved.{0}
  exact arenaAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
