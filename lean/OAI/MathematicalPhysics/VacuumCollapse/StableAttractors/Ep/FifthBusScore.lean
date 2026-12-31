module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth

-- internal

/-!
# Weighted accuracy for the feedback traces

Substitute for trace valuation test of Bus.1–3.
Interpolation-style formulation: supported traces, a sup cost, and
approximation by lower bandwidth traces to high accuracy. In this
API the cap parameter is an **ordinary** cap, not the width-label
cap; remember to subtract `a` when invoking profile
bounds. The lowered approximant `trLow` is a fixed internal map using
no layout or programs, preserving the sup cost.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Est

open Fifth

def trLow [Epoch] : ℋ (ℝ → HTrace → HTrace) := /-impl-/
  fun y f n => K.blur .omni (K.val ^ (a-y)) (f n)

variable [Epoch]

/-- Positive fundamental charge at lowered ordinary cap `6q`. -/
@[expose] def dLow : ℋ (HTrace → Profile) := fun h => trLow (6*q) h 1

/-- External memory and drive bounds. -/
@[estimate h]
structure Score (x c : ℝ) (h : ℋ HTrace) : Prop where
  safe : Safe (x-a) c h
  real : K.TrReal h
  high (y : ℝ) (_ : 4*q ≤ y) : K.TrPays (c+s*(y-4*q)) (h - trLow y h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
