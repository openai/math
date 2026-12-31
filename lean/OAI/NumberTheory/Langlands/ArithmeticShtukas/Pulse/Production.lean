module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Film
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.Screen

/-!
# Pulse transfer API on a physical screen
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections Meters

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower}


/-- Individual fibers, prior to any regrouping. -/
abbrev meter (M : Sky.Screen B N (Physical.script T)) : Meter B N :=
  fun _ ω => Physical.model (M.eval ω)

/-- Lag sensors and short films in the horizontal region. -/
structure Production (M : Sky.Screen B N (Physical.script T)) (E : GField) (w : ℝ) : Prop where
  lag {hor : Region N} : Horizontal B N E hor → LagAPI B N E T (meter M) hor w
  film {hor : Region N} : Horizontal B N E hor → FilmAPI B N E T (meter M) hor w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
