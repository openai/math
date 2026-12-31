module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Basic.Complex.Basic

/-!
# Printing program syntax

Two senders (`false` early and `true` late/actuator). Three early beams
are shared across all early spots; late spots each have dedicated beams.
See `Pose` for admissibility, `Raster` for semantics. Send.1–2.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

/-- One late drive. Its `ℕ` index (“spool”) is shared with one more drive;
the two associated spots are calibrated together. -/
abbrev Spout := ℕ × Bool

/-- One carrier printing beam (and its supplying final gate). -/
inductive Fibre
  | early (i : Fin 3)
  | late (j : Spout) (b : Bool)
  deriving DecidableEq, Inhabited

def Fibre.sender : Fibre → Bool
  | .early _ => false
  | .late .. => true

/-- An ordered pair of printing beams. -/
inductive Loom
  | early (i : Fin 3)
  | late (j : Spout)
  deriving DecidableEq, Inhabited

def Loom.sender : Loom → Bool
  | .early _ => false
  | .late _ => true

/-- Select beam (`false` = A, `true` = B). -/
def Loom.beam : Loom → Bool → Fibre
  | .early i, false => .early i
  | .early i, true  => .early (i + 1)
  | .late j, b => .late j b

@[simp] theorem Loom.sender_beam (l : Loom) (b : Bool) :
    (l.beam b).sender = l.sender := by
  cases l <;> cases b <;> rfl

/-- Color (frequency family) of one printing spot. -/
inductive Tint | P | Q | act
  deriving DecidableEq, Inhabited

def Tint.sender : Tint → Bool
  | .act => true
  | _ => false

/-- A glyph (piece of the programmed signal), prescribing
the *positive carrier charge*. Argument Y is in unscaled labels. -/
abbrev Glyph := X 3 → ℂ

/-- One atom of the fast program. `ω` gives the modulation along the specified
fast direction in units of K^x, and `p` the whole profile (including modulation). -/
structure FlashAtom where
  ω : ℝ
  p : Glyph
  deriving Inhabited

/-- One printing spot.
`probe` is used at the early sender to give the spot the Q frequency family.
`center` is the spacetime center, in centered aligned coordinates at epoch zero; looked at in
the corresponding relative coordinates in any other epoch. `u` records time relative
to the vertex on the K^(-l) scale. Each beam has a modulation direction in the dual
of its unscaled labels and a fast program given by summing atoms. (The *bias*
profile is standard at the given center.) -/
structure Spot where
  loom : Loom
  probe : Bool
  u : ℝ
  center : X 4
  fastDir : Bool → X 3
  atoms : Bool → Multiset FlashAtom
  deriving Inhabited

def Spot.tint (s : Spot) : Tint :=
  if s.loom.sender then .act else if s.probe then .Q else .P

@[simp] theorem Spot.sender_tint (s : Spot) : s.tint.sender = s.loom.sender := by
  unfold tint
  cases s.loom.sender <;> cases s.probe <;> rfl

/-- Spots to be emitted at one epoch. -/
abbrev Album := Multiset Spot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
