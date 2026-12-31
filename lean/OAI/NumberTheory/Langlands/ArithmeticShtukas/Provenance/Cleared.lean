module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Credentials
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Issue
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Public
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Famous
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.CloudKitchenClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure

/-! Credentials. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications _root_.Filter HalfDay
open scoped AG.Concrete Concrete
open scoped MotionKit

public theorem credentials [Zenith] : ∀ᶠ t in season, Credentials t := by
  have := motionKit
  have := Ribbon.api
  filter_upwards [orders, eventually_public, recognized, trial_shakes, cap_date,
    tendsto_day.eventually Day.ecology, dine] with t h p r s c e d
  exact {
    orders := h
    retakes o := retakes o.r (p o.p o.b o.e)
    recognized := r
    shakes := s
    cap_date := c
    ecology := e
    dining := CloudKitchen.invite _ (Vitrine.valid_bias _) d
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
