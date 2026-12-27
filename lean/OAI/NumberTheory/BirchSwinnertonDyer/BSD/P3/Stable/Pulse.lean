module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Peak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Cloth

/-!
# The signal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real MeasureTheory

/-- Window in the error estimate, with analytic bounds. -/
structure Pulse where
  w : Window
  U : ℝ
  L : ℝ
  pitch : Pitch w
  radius : 0 < U
  slope : 1 ≤ L
  mass : (∫ t, w t) = 1
  time : ∀ t, 0 < w t → |t| ≤ U
  lip : ∀ t s, |w t - w s| ≤ L * |t-s|

def Pulse.c (P : Pulse) : ℝ := P.L + exp (P.U + 1)
def Pulse.h (P : Pulse) : ℝ := 2 * P.U * (P.c + 3)
def Pulse.width (P : Pulse) (ε : ℝ) : ℝ := 1 - P.h * ε

lemma Pulse.c_pos (P : Pulse) : 0 < P.c := by
  unfold c
  linarith [P.slope, exp_pos (P.U + 1)]

lemma Pulse.h_pos (P : Pulse) : 0 < P.h := by
  have : 0 < P.U := P.radius
  unfold h
  have := P.c_pos
  positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
