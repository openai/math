module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.PP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenLoc

/-!
# Ordinary interval specification on a chosen screen

We need this for simultaneous realization (the resolution BX in Paper
one). In particular the generic solution is exactly the chosen shot, not
a separate choice for this problem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Meters

abbrev views (T : PlaceTower) (n : ℕ) : Views (T.K n) :=
  fun _ => through T le_rfl

variable {o : OrdFrame} {T : PlaceTower} {B : Base}
  {C : GField → ℝ} {N : Sky o.kit B.R} (S : Sky.Screen B N (narrow o T C))

abbrev bandWorld (T : PlaceTower) (N : Sky o.kit B.R) (n : ℕ) :=
  N.world (fun v : FinPlace (T.K n) => B.place _ v.toPlace)

abbrev cameras (n : ℕ) : Cameras (bandWorld T N n) :=
  fun p v => Ordinary.model (S.loc p (B.place _ v.val.toPlace))

structure ScreenBands : Prop where
  pp (n p v) : ShowsPP (cameras S n p v)
  intervals (n) : Band.Intervals (views T n) (cameras S n)
  shot (n) (b : Bin (T.K n)) (m : o.Axes) (w : o.Width) (hw : b.h * Real.log 2 < w.w) :
    Band.Solution (views T n) (cameras S n) b m w (S.shot ⟨⟨_,b,m,w⟩,hw⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
