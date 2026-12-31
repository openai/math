module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs

/-!
# Pin dynamics: the discrete system of Ik1

The index `n` increases towards the past; the maps are backwards step maps. At this
interface we use linear coordinates on the six-dimensional space of spacetime slopes,
including *all* slopes, not just null slopes. The extra dimension is harmless: since
the orbits of interest are null, we can subtract a multiple of a nullity defect in
the backwards step to get the desired expanding behavior on the extra dimension.
This way we can use linear charts throughout.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

open Filter
open scoped Topology

/-- Coordinates adapted to pin dynamics. The mnemonic is q-p-x, for the contracting,
expanding and central coordinates respectively (for backwards time). -/
abbrev QPX := V 2 × V 3 × ℝ

/-- Linear model of the pin map, in adapted coordinates. -/
def PinLinear (d : QPX →L[ℝ] QPX) : Prop :=
  ∃ (A : V 2 →L[ℝ] V 2) (B : V 3 ≃L[ℝ] V 3),
    ‖A‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
      ∀ y, d y = (A y.1, B y.2.1, y.2.2)

/-- Abstract discrete hypotheses at the pin. `S` includes only those states coming
from the generators under consideration; it is not assumed to contain an open set or
even to be nonempty.

`collapses` gives convergence to the pin, but not a rate. This hypothesis cannot in
general yield exponential convergence: the generators may drift collectively in the
center direction. Instead one proves exponential convergence of their *differences*,
using `achronal`.
-/
structure PinSystem (step : ℕ → QPX → QPX) (S : ℕ → Set QPX) : Prop where
  stays : ∀ᶠ n in atTop, Set.MapsTo (step n) (S n) (S (n + 1))
  collapses : ∀ U ∈ 𝓝 (0 : QPX), ∀ᶠ n in atTop, S n ⊆ U
  achronal : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x ∈ S n, ∀ y ∈ S n, |(x - y).2.2| ≤ ε * ‖x - y‖
  model : ∃ f, TendsCAt 1 atTop step f 0 ∧ PinLinear (fderiv ℝ f 0)
  slow : ∀ᶠ x in 𝓝 0, SlowCAt atTop (fun n : ℕ => (n : ℝ)) step x

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
