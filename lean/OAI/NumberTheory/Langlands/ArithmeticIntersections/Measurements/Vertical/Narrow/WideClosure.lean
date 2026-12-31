module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Wide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.LateralRay

/-!
# Uniform splits

This supplies the input `WideAPI` for the narrow theory. It works
with the broad sectionwise extension budgets, strengthened by a
common fee window across the family and appended-program guarantees.
See `Wide` for precise inputs/outputs. Proof route:

* `Bandwidth`: realization, composition and diagonalization with
  these budgets.
* `Cut` adapts `World.prints_cut` (in `World.WorldCut`), with a single vertical cut per component.
* Then `Beam`, `Side`, `Resolve`, `Ray` adapt the apartment split.
  We still use the routewise estimates for
  the center and two side strips. The pad, baseline fee (eventually),
  step indices, rails, secured anchors of rays, and final signal
  can all be chosen uniformly: at the diagonal steps we impose
  sectionwise conditions via `Family.uniform`, e.g. for a countable
  set of budget slacks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

theorem narrowWide [Engine] [Nontrivial N] (A : Family p N κ) : WideAPI A := by
  exact {
    vertical hx _ hc := Family.World.cut hx hc
    split hx a _ _ hh := Family.World.wide_split hx a hh
  }

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
