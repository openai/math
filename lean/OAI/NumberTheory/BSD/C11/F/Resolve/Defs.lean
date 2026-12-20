module

public import OAI.NumberTheory.BSD.Prob.Label
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR MeasureTheory

variable {L : Type*} [RankLat L] {α : Type*} [MeasurableSpace α]

/-- Slope-law resolution by a score. -/
structure Resolved (D : Degree L) (x : Label L α) (g : α → ℝ) : Prop where
  integrable : Integrable g x.mass
  reg (s : Set α) : D.reg (x.ev s)
  d {s : Set α} (hs : MeasurableSet s) : D.d (x.ev s) = ∫ a in s, g a ∂x.mass
  call (t : ℝ) : D.call t = ∫ a, max (g a - t) 0 ∂x.mass

end OAI.NumberTheory.BSD.Degree
