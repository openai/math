module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Sound

/-!
Detection of a label value from the central projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

/-- A test of the world (in a member price system), at finite price,
seeing just the designated label. -/
def Family.World.Pointed {A : Family p N κ} (w : A.World) (l : L) : Prop :=
  ∀ᶠ n in A.U, ∃ i, ∃ d : Desk (A.scene n i) (Ls n),
    d.Tests (A.policy n i) (A.pins n) (w.k n) ∧ d.base.price ≠ ⊥ ∧ d.base.price ≠ ⊤ ∧
    ∀ k, κ n (d.g k) = l

/-- The signal of a finite alphabet is a linear combination of the
bits of its singleton events. Project it to *any* cell containing zero.
If the result is zero, the value at the designated label must be zero too. -/
class Focus (A : Family p N κ) [Sound A] : Prop where
  eq_zero {X : Type} [Fintype X] {w : A.World} {l} {t : ℝ}
    (U : Assembly.Model A.data) [U.Good]
    (pin : w.Pointed l) (x : L → X) (h : ∀ B, w.Holds (0, t) (x ⁻¹' B))
    (y : X → Cp p) (a : Apt N) (C : Cell Plane) (c : 0 ∈ C)
    (z : (U.cuts w t a).proj C
      (∑ j, algebraMap _ _ (y j) * U.bit w t (x ⁻¹' {j})) = 0) :
    y (x l) = 0

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
