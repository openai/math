module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Production
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Patent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Console
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PieceAPI

/-!
# Reduction of Production to installation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections Meters

variable {B : Base} {N : Sky finiteKit B.R} {T : PlaceTower}


abbrev hall (M : Sky.Screen B N (Physical.script T)) (E : GField) (w : ℝ) : House B N E :=
  house E T (meter M) w fun p => Physical.model (M.prime p)

structure Matinee (M : Sky.Screen B N (Physical.script T)) (E : GField) (w : ℝ) : Prop where
  feature : Production M E w
  bonus [Patent] {hor : Region N} : Horizontal B N E hor → RushAPI B N E T (meter M) hor w

structure Premises (M : Sky.Screen B N (Physical.script T)) (E : GField) (w : ℝ) : Prop where
  lit : (hall M E w).Lit
  acoustic : (hall M E w).D.Acoustic
  initial {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] :
    PieceAPI B N E T (meter M) w → ∀ e : Scene.Key ι E, (hall M E w).D.Stage (κ := κ) ∅ e
  output : (hall M E w).D.Installed → Matinee M E w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
