module

public import OAI.NumberTheory.Langlands.EN.Piece
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Reading rays, entropy and heating

`heat` flows toward the reading end, at reading speed. Negative times
return the input. The reading direction `readDir` (with rays from all
base points) is defined by its ray from zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- The reading line. We use nonnegative times (reading ray). -/
def readLine (G : Geo K) (p : Piece A B) (t : ℝ) : State G A :=
  push p.coord.symm (anchor G B t ⊗ₑ 0)

/-- Tag (reading at unit time). -/
def tag (G : Geo K) (p : Piece A B) : State G A :=
  readLine G p 1

/-- Direction of a reading ray. -/
def readDir (G : Geo K) (p : Piece A B) : Tits (State G A) :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = readLine G p t

/-- Entropy of reading the piece in state `x`. -/
def entropy (p : Piece A B) (x : State G A) : ℝ :=
  (readDir G p).busemann 0 x

/-- Heat the piece from a state. -/
def heat (p : Piece A B) (x : State G A) (t : ℝ) : State G A :=
  (readDir G p).ray x t

end OAI.NumberTheory.Langlands.EN
