module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Shiny
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.RegionalClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.IvoryClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Tour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Mint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseTransmit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.BronzeLaw.CloseBronze
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-! The year agenda: booking appointments at eligible locations. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications
open _root_.Filter Telemetry
open scoped AG.Concrete Concrete

theorem dawn [Zenith] :
    ∀ᶠ t in season, ∀ α : Preamble t.W, α.Rooted t.d →
      ∃ e : Ephemeris α, e.Accepted t.d ∧ e.Shiny := by
  have := Bear.haveTransmitLaw
  have := Camera.BronzeLaw.proved
  have := Supply.standardLaw
  refine (amberLaw.and ivory).mono fun t ht α rt => ?_
  obtain ⟨e, h⟩ := rt.accepted ht.1 (ht.2 ht.1)
  exact ⟨e, h, mint rt.readyHall
    (fun sun d j p _ v => (h.addresses.hall sun d j p).right v) h.quoted h.clear⟩
