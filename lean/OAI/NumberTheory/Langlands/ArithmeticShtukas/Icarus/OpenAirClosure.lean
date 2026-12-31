module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.OpenAir.Law
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Show.Cabaret
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PorcelainClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FlorinClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FerryClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SailLaw.SailActivation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose

/-! # EP closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open LatticeModifications

theorem openAir : OpenAir := by
  have := Alps.agenSummons
  have := Alps.porcelainSummons
  have := Alps.florinLaw
  have := Cart.SailLaw.proved
  have := PIT.Forge.DialLaw.proved
  have := PIT.bareHand
  have := sealLaw
  exact {
    halfway := fun sep snow z _ p _ s =>
      s.halfway z p sep snow (Alps.ferryLaw snow sep) }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
