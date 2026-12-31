module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Theory
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Author
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Chord
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.BrewLaw.BeakerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw.OpenSlot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.OfferLaw.Fledged
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.TradeLaw.TradeSeal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseWinch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.CloseTrial
import OAI.NumberTheory.Langlands.Price.MultiPullClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

set_option autoImplicit false

open _root_.CategoryTheory DG Filter _root_.Topology MeasureTheory
open LatticeModifications Supply Emission Cache Replay
open Galley Mountain Clearance Stitch Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {S : Store} {r : S.Routes} {a o : Room K r}
variable {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable [Db.Law] [Probe.PricingAPI] [MintLaw] [RoofLaw]

attribute [local instance]
  DayLaw.proved haveCastLaw haveCanvasLaw sealLaw BrewLaw.proved inkLaw
  PIT.Rollout.tools havePrismLaw Test.pianoLaw SlotLaw.proved Pelican.OfferLaw.proved
  Atlas.TradeLaw.proved winchLaw lanceOk enlargeOk shrinkOk roundOk
  trialAPI Price.multiPullAPI_closed

theorem successful [S.Pulls] [a.U.CI] [o.U.CI] {e : Link a o} {x y : Panel} {d : ℕ} :
    Successful W μ e x y d (stroke r) (Author μ e x y d) (Author μ e y x d) := by
  exact successfulAux

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till
