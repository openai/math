module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Re-Gaussianizing a stationary metric

The stationary pilots in ADS `tglide` are constructed by a feedback.
In that procedure we can keep a frozen Gaussian reference chart,
while metrics change on its domain. This file gives the contract for a
local tool: making a metric Gaussian again near the central surface, by
another change of coordinates.

Coordinates here (t,z,n,s), n the normal coordinate. We work on narrow
sleeves. The metric is close to Gaussian there; we need not assume
derivatives have price zero. For the comparison theorem it is essential
that only a *value* estimate is required, and that it may concern a
smaller sleeve than those used in constructing the coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc

variable [Zoom]

abbrev Metric := KV 4 → KMat 4 4
abbrev Change := KV 4 → KV 4

def sleeve (w : ℝ) : Set (KV 4) := {x | High w (x 2)}

def normalRow : KV 4 := Pi.single 2 1

/-- Input conditions. Helpers `slide`, `flip`, `Deck` as for
glider charts. -/
structure Good (w : ℝ) (g : Metric) : Prop extends Adapted w (sleeve w) g where
  nonneg : 0 ≤ w
  val {x} : x ∈ sleeve w → Price 0 (g x)
  det {x} : x ∈ sleeve w → ExactPrice 0 (g x).det
  row {x} : x ∈ sleeve w → High 0 (g x 2 - normalRow)
  symm {x} : x ∈ sleeve w → (g x).IsSymm
  toric {x} : x ∈ sleeve w → ∀ t z, g (slide t z x) = g x
  periodic {x v} : x ∈ sleeve w → Deck v → g (x + v) = g x
  rev {x} : x ∈ sleeve w → ∀ i j,
    g (flip x) i j = ![-1,-1,1,-1] i * ![-1,-1,1,-1] j * g x i j

/-- Properties of a coordinate change (either direction). -/
structure Nice (w : ℝ) (f : Change) : Prop extends Adapted w (sleeve w) f where
  fixing {x : KV 4} : x 2 = 0 → f x = x
  into {x : KV 4} : x ∈ sleeve w → f x ∈ sleeve w
  tiny {x} : x ∈ sleeve w → High w (f x - x)
  derivative {x} : x ∈ sleeve w → High 0 (jac f x - 1)
  toric {x} : x ∈ sleeve w → ∀ t z, f (slide t z x) = slide t z (f x)
  periodic {x v} : x ∈ sleeve w → Deck v → f (x + v) = f x + v
  rev {x} : x ∈ sleeve w → f (flip x) = flip (f x)

/-- Forward and backward change. -/
structure Outcome (w : ℝ) (g : Metric) (φ ψ : Change) : Prop where
  forward : Nice w φ
  backward : Nice w ψ
  left_inv {x} : x ∈ sleeve w → ψ (φ x) = x
  right_inv {x} : x ∈ sleeve w → φ (ψ x) = x
  row {x} : x ∈ sleeve w → pull g φ x 2 = normalRow

end

open ZoomCalc

/-- Construction and comparison.

The comparison applies to changes from this construction (not claiming
uniqueness under arbitrary hypotheses). When two metrics to be
Gaussianized differ at price p on the sleeve with width v, both changes
differ better than price p+v there.
-/
class Theory where
  φ [Zoom] (w : ℝ) (g : Metric) : Change
  ψ [Zoom] (w : ℝ) (g : Metric) : Change
  outcome [Zoom] {w g} : Good w g → Outcome w g (φ w g) (ψ w g)
  compare [Zoom] {w w' v p g g'} :
    Good w g → Good w' g' → w ≤ v → w' ≤ v → 0 ≤ p →
    (∀ x ∈ sleeve v, Price p (g x - g' x)) →
    ∀ x ∈ sleeve v,
      High (p + v) (φ w g x - φ w' g' x) ∧ High (p + v) (ψ w g x - ψ w' g' x)
  fixed [Zoom] {w g} :
    Good w g → (∀ x ∈ sleeve w, g x 2 = normalRow) →
    ∀ x ∈ sleeve w, φ w g x = x ∧ ψ w g x = x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG
