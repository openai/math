module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Voltage
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WaterClose
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Contraction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ProvidedClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorClose

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission

public theorem bronze_law : BronzeLaw := by
  intro _ _ _ _ _ _ K _ I S A _ U _ M _ b c hb hc
  have := waterLaw
  have := DayLaw.proved
  have := Shuttle.ticketLaw
  have := enlargeOk
  have := shrinkOk
  have := provided_closed
  exact Voltage.drop_bound approxAPI reactor_law hb hc

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
