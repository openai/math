module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp

/-!
# Compact-generator tests

Quantitative statements at the launch signal. These are the four
compact generators, acting by Lie derivative on amplitudes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Wave Wave.WStable
open scoped InnerProductSpace

variable [Request] [Design]

section

variable [Moment]

/-- Compact moment of a real amplitude; in particular the first
one is the energy in our normalization. -/
def blue (q : Tune) (t : ℝ) (x : V 3) : ℝ :=
  (⟪q, Tune.J (Tune.cardLie t x q)⟫_ℂ).re

structure DeepBlue (q : Tune) : Prop where
  upper : |blue q 1 0| ≤ (d ^ Bb) ^ (-0.3 : ℝ)
  gap (x : V 3) : ‖x‖ ≤ 1 →
    |blue q 0 x| + d ^ (c 160 : ℝ) ≤ |blue q 1 0|
  lower (t : ℝ) (x : V 3) :
    ‖(t, x)‖ ≤ d ^ (-(c 160 : ℝ)) * ‖Tune.cardLie t x q‖

end

class BlueGram [Scene] [Signal] : Prop where
  blue : Ev (DeepBlue Signal.signal)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
