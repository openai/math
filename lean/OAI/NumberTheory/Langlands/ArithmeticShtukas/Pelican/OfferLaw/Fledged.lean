module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.OfferLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Thrive
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.ScannerLaw.CloseScanner
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseWinch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.ArchLaw.Warm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationLaw.CloseInflation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Bill
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.KeeperLaw.CloseKeeper
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.IncomeLaw.CloseIncome
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.AirAt
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Tusk.Bake

/-!
# Wiring the offer
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open LatticeModifications

theorem OfferLaw.proved : OfferLaw := by
  have gas : Fuel := {
    ink := Galley.inkLaw
    wakes := Galley.wakeLaw
    cert := Galley.certLaw
    winch := Galley.winchLaw
    tuner := Galley.antennaLaw
    sealed := sealLaw
    prism := havePrismLaw
    roll := PIT.Rollout.tools
    roof := DG.roofLaw
    scan := Cache.ScannerLaw.proved
    pairs := Price.relationAPI_closed
    brody := Price.brody_closed
    forecast := inferInstance
    boxed := inferInstance
    pricing := inferInstance
    patch := inferInstance
  }
  have seat : SeatLaw := ⟨@Dace.billed, by
    intro _ _ _ _ r _ _ _ h
    exact h.atLayout (Podium.cache_valid r)⟩
  exact @OfferLaw.thrive gas seat Dace.KeeperLaw.proved Dace.IncomeLaw.proved
    Podium.ArchLaw.proved Tusk.bake Galley.strapLaw inferInstance Podium.InflationLaw.proved

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
