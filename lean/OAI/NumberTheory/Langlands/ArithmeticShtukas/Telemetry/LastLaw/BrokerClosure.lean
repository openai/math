module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Last
import OAI.NumberTheory.Langlands.ArithmeticShtukas.PinBroker.Play
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.WardAPI.WardClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.ArchLaw.Warm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw.OpenSlot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.BrewLaw.BeakerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.Price.MultiPullClosure
import OAI.NumberTheory.Langlands.Recording.HasReadPerm.ReadPermClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.LatticeModifications.LieClosed

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open DG LatticeModifications PIT Galley Podium PinBroker

theorem LastLaw.proved : LastLaw := by
  have := ArchLaw.proved
  have := SlotLaw.proved
  have := Arch.WardAPI.proved
  have := BUP.Law.proved
  have := Recording.HasReadPerm.proved.{0}
  have := Price.multiPullAPI_closed
  have := Rollout.tools
  have := sealLaw
  have := havePrismLaw
  have := BrewLaw.proved
  have := inkLaw
  have := Base.haveDual
  have := Stock.stepLaw
  have := haveOkLie
  apply play
  intro K _ _ S r a o e d x y _ _ _ _ _ _ _ Z W _ _ _ _ _ μ
  exact Till.successful

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
