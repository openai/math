module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthTwistDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain

/-!
# Screen hypotheses and gate shift compatibility

The same `τ` can be used for multiple rows, as needed e.g. for
`Glide` on the full gate.
Standard `τ` is `X.cons 1 0` (Minkowski time covector).

All caps here are in **width** coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K χ)
variable [Epoch]

/-- Screen admissible at all ports. -/
structure ScreenOK (g : ℋ Gate) (τ : ℋ (X 4)) : Prop where
  bd : K.Bd 0 τ
  lo {a : ℋ Addr} : Ev (a ∈ g.ports) → K.Lo 0 (dotProduct τ (g.label a).ray)
  pos {a : ℋ Addr} : Ev (a ∈ g.ports) → Ev (0 < dotProduct τ (g.label a).ray)

/-- Quadratic screen on one row. -/
structure SingleScreen (x : ℝ) (g : ℋ Gate) (k : ℋ Addr) (τ : ℋ (X 4)) : Prop
    extends ScreenOK g τ where
  mismatch : ∃ (c : ℋ ℝ) (b : ℋ (X 4)), K.Bd x b ∧
    Ev (g.mismatch k = (Quad4.screen τ (K.val ^ χ) c b).eval)

/-- Unchirped. -/
def FlatPhase (g : ℋ Gate) (k : ℋ Addr) : Prop :=
  Ev (g.mismatch k = 0)

/-- Mismatch slow under translations of cost `> x`. -/
def SlowPhase (x : ℝ) (g : ℋ Gate) (k : ℋ Addr) : Prop :=
  ∀ d : ℋ (X 4), K.Fine x d → K.TwistRow (g.recipe.row k) g.label g.chirp d 0

/-- Slide a row along a screen, sufficient condition for cap transmission. -/
structure GlideRow (x : ℝ) (g : ℋ Gate) (k : ℋ Addr) (τ : ℋ (X 4)) : Prop
    extends ScreenOK g τ where
  twist : ∀ d : ℋ (X 4), K.Fine x d → Ev (dotProduct τ d = 0) →
    K.TwistRow (g.recipe.row k) g.label g.chirp d 0

/-- Slide all rows along a common screen. -/
structure Glide (x : ℝ) (g : ℋ Gate) (τ : ℋ (X 4)) : Prop extends ScreenOK g τ where
  row {k : ℋ Addr} : Ev (k ∈ g.recipe.keys) → GlideRow x g k τ

/-- Compatibility for a row. For an ordinary shift use label frequencies zero. -/
structure ShiftRow (g : ℋ Gate) (k : ℋ Addr) (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)) :
    Prop where
  twist : K.TwistRow (g.recipe.row k) g.label g.chirp d ω
  stable {a : ℋ Addr} : Ev (a ∈ g.ports) → K.StableFreq (ω a)

/-- Compatibility for the full gate. -/
structure ShiftGate (g : ℋ Gate) (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)) :
    Prop where
  twist {k : ℋ Addr} : Ev (k ∈ g.recipe.keys) →
    K.TwistRow (g.recipe.row k) g.label g.chirp d ω
  stable {a : ℋ Addr} : Ev (a ∈ g.ports) → K.StableFreq (ω a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
