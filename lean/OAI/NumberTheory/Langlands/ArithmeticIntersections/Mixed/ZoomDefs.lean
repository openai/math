module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Amp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass

/-!
# Zoom of a spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

abbrev zoomFactor (c : ℝ) := Real.exp (-c)

@[instance_reducible] def Hub.dilate (x : Hub R) (c : ℝ) : Hub R where
  X := x.X
  L i := x.L (zoomFactor c • i)
  slot F f := x.slot F ((Glass.zoom c).read f)

@[instance_reducible] def Spindle.dilate (s : Spindle R) (c : ℝ) : Spindle R where
  node w := ((s.hub (zoomFactor c * w)).dilate c).toNode
  slot w := ((s.hub (zoomFactor c * w)).dilate c).slot
  rad w v i := s.rad (zoomFactor c * w) (zoomFactor c * v) (zoomFactor c • i)

/-- Zoom from width `exp (-c) * w` to width `w`, using an amplifier of rank `exp c`. -/
abbrev Hub.zoom (x : Hub R) (c : ℝ) (Z : R.Bundle) : Hub R :=
  (x.dilate c).amp Z

/-- Zoom from width `exp (-c) * w` to width `w`, using an amplifier of rank `exp c`. -/
abbrev Spindle.zoom (s : Spindle R) (c : ℝ) (Z : R.Bundle) : Spindle R :=
  (s.dilate c).amp Z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
