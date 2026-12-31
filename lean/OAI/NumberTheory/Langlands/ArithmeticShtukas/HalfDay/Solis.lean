module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Reservations
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Radio
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Casting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.EscrowClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Income
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Provisions
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseTransmit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Shuttle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.BrightClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.SolisClosure

/-!
# Solis: awards on the dawn frequency

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

set_option backward.isDefEq.lazyProjDelta false

open Telemetry Aero

theorem solis [Zenith] :
    ∀ᶠ t in season, t.Each fun x => ∀ (α : Preamble t.W) (e : Ephemeris α),
      e.Accepted t.d → ∀ c, Awards (e.radio.band (q := α.pole) (α.origin 1).Valid) x c := by
  have := Bear.haveTransmitLaw
  let := motionKit
  have := MotionKit.grow
  have := Stock.stepLaw
  have := PIT.Rollout.tools
  have := Pair.TransmitterAPI.proved.{1,1}
  have := Pair.ValueAPI.proved.{1,1}
  have := Pair.PlotAPI.proved.{1,1,1}
  have := DG.Db.law

  filter_upwards [rationed, eventually_income, sails] with t r inc ys p b k α e h c
  have := t.hasDonors
  have tm := timetable t.W.regSky_bright.inert h
  have i := inc p b k
  obtain ⟨y,ox,oy,cy,ax,ay,opp,route⟩ := ys p b k _ α.short c
  exact tm.awards (estateEscrow _) i.sunny h.quoted.reserves r i.comfort cy ax ay opp route

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
