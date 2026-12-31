module

public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.Win.WinRoom

/-!
# Rooms realizing arithmetic systems geometrically
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I : Type} {n : I → ℝ} (R : AR n)

/-- Rooms at a place of an arithmetic system. -/
abbrev Room (S : R.Stationary) (v : I) (X : R.C) :=
  Win.Room (S.clock v X) (len R.G (R.gen X))

/-- Families of rooms. -/
abbrev Rooms (S : R.Stationary) := ∀ v X, R.Room S v X

def rooms [Win.RoomAPI] (S : R.Stationary) : R.Rooms S :=
  fun v X => Classical.choice (Win.RoomAPI.nonempty (S.clock v X) (R.win_law v X))

end OAI.NumberTheory.Langlands.AR
