module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PlateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationEarly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ScreenBandsAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.BandProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read

/-! # After the upgrade of the plate -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Arith

theorem bands_of_price [Fire] [BoxBranchAPI] [PairAPI] [WidthTheory]
    [HaveGroupingKit] : ScreenBandsAPI where
  bands G _ _ S h := by
    have := G.blue
    let P := Plate.mk S h
    obtain ⟨f,i⟩ := (PairAPI.offer G P).upgrade
    have := readTheory
    exact P.screenBands f i

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
