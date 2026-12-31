module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumLaw
import OAI.NumberTheory.Langlands.DrumAnchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WaterClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SnapClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay

/-!
# Drum closure
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications

theorem drumLaw : DrumLaw := by
  have := Emission.waterLaw
  have := themeGrow
  have := Lab.BookLaw.proved
  have := snapLaw
  have := Emission.bareDepotLaw
  have := sealLaw
  have := DayLaw.proved
  exact ⟨Drum.gala Caravel.law⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
