module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Casting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Daypath
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseTransmit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-!
# Radio reception at dawn

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

set_option backward.isDefEq.lazyProjDelta false

open Telemetry

theorem reception [Zenith] :
    ∀ᶠ t in season, ∀ (α : Preamble t.W) (e : Ephemeris α),
      e.Accepted t.d → e.radio.Receives (α.origin 1).Valid := by
  have := Bear.haveTransmitLaw
  have := Emission.bareDepotLaw
  let := motionKit
  have := MotionKit.grow
  exact .of_forall fun _ _ _ h _ hv => .of_forall fun _ => (Aero.daypath h hv).receiver

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
