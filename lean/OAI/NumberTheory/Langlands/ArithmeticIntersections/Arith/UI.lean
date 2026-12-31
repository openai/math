module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong

/-!
# Uniform integrability for arithmetic limits

Declared via transforms to keep definitions light.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter

variable {I : Type} {R : I → Arith}

/-- Admissibility (amb:ui). -/
structure UI (U : UFrame I) (A : ∀ i, (R i).Bundle) : Prop where
  rank : ∃ c : ℝ, ∀ᶠ i in U.f, (A i).rank ≤ c
  upper (ε : ℝ) : 0 < ε → ∃ t, ∀ᶠ i in U.f, (A i).tiltSup [] t ≤ ε
  lower (ε : ℝ) : 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
    (A i).tiltSup [] (-t) ≤ ((A i).deg + t * (A i).rank + ε : ℝ)

/-- Tightness of cuts (approximation by bounded-cost families).
We write out rank distance here; metric imported elsewhere. -/
def Tight (U : UFrame I) (A : ∀ i, (R i).Bundle) (X : ∀ i, (A i).Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ᶠ i in U.f, ∃ Y : (A i).Cut,
    c ≤ (A i).d Y ∧
    (R i).rank (X i ⊔ Y).obj - (R i).rank (X i ⊓ Y).obj < ε

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
