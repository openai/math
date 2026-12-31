module

public import OAI.NumberTheory.Langlands.EN.Shift
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Emission and temperature bounds

Paper 7 wave-entropy `Wflag:def:emission`, wave-measurements
`Wv:gates:def-arrow`, `Wv:gates:def-caps`. We allow arbitrary value maps
as in wave-entropy, and actions of labels (`Shift`) to phrase upper caps
e.g. on parts not themselves split off in the state.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K} {B : ALab K}

/-- Displacement under a gate. -/
def displacement (g : Gate A A) (x : State G A) : ℝ :=
  dist (push g x) x

/-- Displacement under a shear (ρ). The order is source then target. -/
def disp (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) : ℝ :=
  displacement (shear B f) (x ⊗ₑ y)

/-- The emission test: does `x` emit `f` to `y`? -/
def Emit (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) : Prop :=
  push (shear B f) (x ⊗ₑ y) = x ⊗ₑ y

/-- Emission test on the same additive label. -/
abbrev Emits (B : ALab K) (x y : State G B.lab) : Prop :=
  Emit B (.id _) x y

/-- Lower cap on a value: add it to a fresh anchor. -/
def Low (B : ALab K) (f : Map A B.lab) (x : State G A) (t : ℝ) : Prop :=
  Emit B f x (anchor G _ t)

/-- Upper cap for a shift: add from a fresh anchor. -/
def High (s : Shift A B) (x : State G A) (t : ℝ) : Prop :=
  push s.gate (anchor G B.lab t ⊗ₑ x) = anchor G B.lab t ⊗ₑ x

/-- Lower and upper bounds. -/
structure Caps (B : ALab K) (x : State G B.lab) (l u : ℝ) : Prop where
  le : l ≤ u
  low : Low B (.id _) x l
  high : High (.reg B) x u

/-- Temperature bounded. -/
def Capped (B : ALab K) (x : State G B.lab) : Prop :=
  ∃ l u, Caps B x l u

/-- Unchanged by negation of the label. -/
def IsEven (B : ALab K) (x : State G B.lab) : Prop :=
  push (negGate B) x = x

/-- The quantitative control property (EA), `Wflag:lem:EN1-EA`.
The permutations to be controlled by a value must form an allowed family,
i.e., a gate. -/
class Control (G : Geo K) : Prop where
  bound {A : Lab K} (B : ALab K) {C : Lab K} (f : Map A B.lab) (x : State G A) (t : ℝ)
      (e : FiberGate B.lab C C) :
    displacement (e.pull f).gate (x ⊗ₑ anchor G C t) ≤ 16 * disp B f x (anchor G B.lab t)

end OAI.NumberTheory.Langlands.EN
