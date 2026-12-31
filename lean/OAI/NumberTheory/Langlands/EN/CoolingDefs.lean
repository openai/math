module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-! Cooling of pieces. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- Negative temperature direction. Unlike the positive direction,
this depends on the complementary coordinate of the piece. -/
def coolDir (G : Geo K) (p : Piece A B) : Tits (State G A) :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = readLine G p (-t)

/-- Cool the piece. -/
def cool (p : Piece A B) (x : State G A) (t : ℝ) : State G A :=
  (coolDir G p).ray x t

end OAI.NumberTheory.Langlands.EN
