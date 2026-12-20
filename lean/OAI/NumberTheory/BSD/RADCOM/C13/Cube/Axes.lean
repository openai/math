module
public import OAI.NumberTheory.BSD.RADCOM.C13.Coordinates
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const

/-!
# Axes and parameters for joint cubes

A tail corresponds to fixed lower bounds `ta tw` on marker widths:
vertical and horizontal, respectively.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Cube
open Mix Translation Cones

variable {n d : ℕ} (p : Fin d → Post n)

abbrev zs := (frames p).mark

abbrev zFrame : Frame n := ⟨zs p, ∅⟩

abbrev refFrame : Frame n := ⟨∅, (frames p).slots⟩

abbrev yWidth (a : Fin d → ℚ) := diagWidth y a
abbrev zWidth (w : Fin d → ℚ) := diagWidth (marks p).Z w

/-- Marker-only tail. -/
abbrev tail (ta tw : ℚ) :=
  mixedDom (marks p).markers ∅ ((marks p).tail ta tw)

/-- The pairing of the markers, at given offset. -/
abbrev offset {Λ : Type*} [Add Λ] (τ : ℕ → Λ) :=
  Pairing.offset (Y d) (mate p) τ

/-- Cone parameters for use throughout a tail.
We keep a quarter-cap bound, when some steps would only need full cap. -/
structure Safe (B : Box) (ta tw : ℚ) (e L : ℝ) : Prop where
  ta_pos : 0 < ta
  tw_pos : 0 < tw
  slope : B.nuHi ≤ L
  pos : 0 < e
  small : 4*e < cap ta tw B.lo

end OAI.NumberTheory.BSD.RADCOM.C13.Cube
