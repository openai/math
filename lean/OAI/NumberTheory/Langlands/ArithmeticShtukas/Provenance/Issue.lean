module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Orders
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Income
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Programmed

/-! Closure: dates supporting standing orders. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]
open scoped MotionKit

public theorem orders : ∀ᶠ t in HalfDay.season, Orders t := by
  have := motionKit
  filter_upwards [HalfDay.executed, HalfDay.eventually_income] with t e h
  exact {
    standing o := {
      rank := (t.W.gsilk _ _).keyed _
      actual _ := t.W.poster_keyed ..
      funding := funding _ _ e.seal o.r.hS o.r.hd o.r.m.short
      sunny := e.sunny
      clearShot := clearShot (x := estate o) _ e.sunny (h o.p o.b o.e).comfort
    }
    program o := programmed _ e.sunny (h o.p o.b o.e).comfort
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
