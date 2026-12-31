module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent

/-!
# Raw reading profile and the clipped implementation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal

structure Range where
  lo : ℝ
  hi : ℝ
  base : ℝ
  pos : 0 < lo
  lt : lo < hi
  heat : 0 ≤ base

/-- Tent variation supported in a fixed interval of positive radii. -/
structure Wave (r : Range) where
  h : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ h x
  vanish : ∀ x, x ∉ Ioo r.lo r.hi → h x = 0
  lip : ∃ K, LipschitzWith K h

def Range.bend (r : Range) (x : ℝ) : ℝ :=
  min (min x (2*x-r.lo)) r.hi ⊔ 0

variable {r : Range}

def Wave.full (w : Wave r) (x : ℝ) : ℝ :=
  r.base * x⁺ + w.h x

def Wave.cut (w : Wave r) (x : ℝ) : ℝ :=
  r.base * r.bend x + w.h x

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
