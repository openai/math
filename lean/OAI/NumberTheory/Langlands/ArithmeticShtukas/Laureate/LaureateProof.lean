module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.LaureateLaw.Laureate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Coronation
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Fock.CloseHotel
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Palette activation

Import privately to activate `LaureateLaw`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open LatticeModifications

attribute [local instance]
  DG.roofLaw Fock.HotelLaw.proved PIT.Rollout.tools havePrismLaw sealLaw
  Carousel.turnLaw Galley.certLaw Galley.wakeLaw Galley.antennaLaw Galley.inkLaw
  Price.brody_closed BUP.law_closed

public theorem laureateLaw : LaureateLaw := by
  exact coronation

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
