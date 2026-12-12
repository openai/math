module

public import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Layout

/-!
# Restrictions with entries in a fixed subring

Analogous to `Layout.Res`, requiring local matrices to have entries
in the subring (in particular we can limit the scalars to integral
elements at a finite place).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- Integral restriction, i.e. restriction via a pure kernel over the subring.
As for `Res`, intended for use under finiteness hypotheses. -/
def IRes {K S X Y : Type} [CommRing K] (R : Subring K)
    (L : Layout S X) (T : X → K) (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → R, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x, y)

end OAI.NumberTheory.Transcendence.Tensor.Layout
