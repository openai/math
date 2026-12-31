module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Turn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Burn
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Seal.RelativeClose
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Carousel activation. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open LatticeModifications

theorem turnLaw : TurnLaw := by
  have := BUP.law_closed
  exact turn_proof

theorem jackLaw : JackLaw := by
  have := BUP.law_closed
  have := Seal.relativeLaw
  exact jack_proof

theorem seatLaw : SeatLaw := by
  have := DG.moritaLaw
  have := jackLaw
  exact seat_proof

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
