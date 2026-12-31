module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseAlpine
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseCharter
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.HomeMover.CloseHomeMover
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseHarbor
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Closure

/-!
# Closing the Travel kit
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications

theorem travelKit : TravelKit := by
  have := DG.roofLaw
  have := harborLaw
  have := Emission.bareDepotLaw
  exact {
    mint := haveMintLaw
    roof := DG.roofLaw
    pricing := Probe.Closure.wiresPricingAPI
    paving := PavingLaw.proved
    bearing := BearingLaw.proved
    charter := CharterLaw.proved
    cableway := CablewayLaw.proved
    mover := HomeMover.proved
    harbor := harborLaw
    grow := themeGrow
    cable := cableKit
    bare := Emission.bareDepotLaw
    bup := BUP.law_closed
    enlarge := Emission.enlargeOk
    canvas := haveCanvasLaw
    day := DayLaw.proved
    cast := haveCastLaw
    dial := PIT.Forge.DialLaw.proved
    kite := Sweep.kite_closed
    pinion := Sweep.pinion_closed
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
