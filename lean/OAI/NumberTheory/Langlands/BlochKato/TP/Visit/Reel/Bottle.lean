module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel

/-!
# Extracting from a paid-for large cube
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

/-- Made available once for the LONG 2W bound. One can further
restrict the available big cube once for all, with linear cost
(in spectator width), to gain cheap control **at the target width**
in successive-layer estimates. A suffix section *rising* into
the controlled part of the big rectangle can be controlled cheaply
after projection (in that suffix rectangle) to any prefix.
Stated for general splits.

This does not require any quantitative straightening of
elliptic gauges for all the intermediate widths. See Cup.
-/
def Reel.Bottle {E : Point} (X : Reel E) (K : ℕ) (m : ℝ) : Prop :=
  ∀ v, 0 < span v → ∀ r : ℝ, 0 < r →
    ∃ s : Set (X.T v).X, E.Compact s ∧
      E.h ((X.T v).B r) s ≤ .ofReal (m * span v) ∧
      ∀ w u p, w ≤ v → Clip w u p → ∀ H : ℝ, 2 ≤ H →
        E.h (X.i w v ⁻¹' s)
          ((X.cut w u p) ⁻¹' (X.T u).B (H ^ K * r)) ≤ .ofReal (m * span u / H)
