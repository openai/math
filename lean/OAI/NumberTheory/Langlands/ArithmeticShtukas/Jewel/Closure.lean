module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Jubilee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Blaze
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rhythm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mount
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.TowLaw.HitchClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.MarinerLaw.MarinerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.WoolLaw.WoolClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.CloseStation
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure

/-! # Awarding the drum challenge through the Wax bridge -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open LatticeModifications Emission

attribute [local instance]
  DG.roofLaw
  Cache.StationLaw.proved
  WoolLaw.proved
  blazeLaw
  rhythmLaw
  TowLaw.proved
  MarinerLaw.proved
  drumLaw
  ticketKit
  bareDepotLaw

theorem jubileeLaw : JubileeLaw := by
  have : BreezeLaw := ⟨fun t => ⟨gale t, shines t⟩⟩
  exact ⟨award (bareLaw _ _).toBasicLaw⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
