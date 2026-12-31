module

public import OAI.MathematicalPhysics.NewtonianGravity.LegBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.TwistSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance

open Ul Pair
open scoped Gauge

section
variable [World]

def spin : Ul (ℝ × Dock) := pair 1 0

def binding : Ul (ℝ × Dock) := pair 0 (pair 0 (pair 0 1))

/-- Tests at the nominal configuration `z` of the (filled) entrance wing.
`v` is the prescribed nonzero planar tangent. -/
structure Boost (T : Setup) (c : Clock) (z : Ul (ℝ × Dock)) (v : Ul Pair)
    (A : Leg ℝ) (L : Ul ℝ) : Prop where
  valid : A.Valid c.p z
  wet {y} : un (y - z) ≺⟦c.p⟧ 1 → A.Wet T y.fst y
  transmission {y} : un (y - z) ≺⟦c.p⟧ 1 → A.q y ≍⟦c.g⟧ 1
  large : 1 ≺⟦c.l⟧ L
  moderate : L ≍⟦c.p⟧ 1
  center : un (A.center z) ≺⟦c.p⟧ 1
  aligned : un (uclm (A.east z) v + std e₁) ≺⟦c.p⟧ 1
  east : un (A.east z) ≼⟦⊥⟧ 1
  north : un (A.north z) ≼⟦⊥⟧ 1
  spin_pos : (ud A.center z spin).fst ≍⟦c.l⟧ L
  binding_pos : (ud A.center z binding).fst ≍⟦c.l⟧ 1
  spin_slope : (uclm (ud A.east z spin) v).snd ≍⟦c.l⟧ L^(4 : ℕ)
  binding_slope : (uclm (ud A.east z binding) v).snd ≼⟦c.l⟧ 1
  curve (w) : un w ≼⟦c.l⟧ 1 →
    (uclm (ud A.east z (Leg.atZero 0 w)) v).snd ≼⟦c.l⟧ L
  normal : (uclm (ud A.north z (Leg.atZero 0 v) * uadj (A.north z)) (std e₁)).fst ≍⟦c.l⟧ L

end

def Spec : Prop :=
  ∀ [World] {T : Setup}, T.Good → Frame.CanSteer T → T.Detect → Twisted T →
    ∀ (c : Clock) (x v : Pair), ‖x‖ < T.r → v ≠ 0 →
      ∃ A L, Boost T c (Leg.atZero 1 (std x)) (std v) A L

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
