module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusField

/-!
# Dyadic Sobolev norms

Fields with a discrete scaling symmetry, on punctured coordinate space.
We work with continuous representatives throughout, allowing low orders
for estimates. Piecewise estimates are `Torus.Bd` statements for localized
packets; global estimates use unnormalized square sum over the period,
to keep many constants uniform for long periods. The periodicity parameter
`k` counts dyadic steps.

As usual, data are fields defined everywhere. Ignore the value at zero!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {E : Type}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity and symmetry. Use `k = 0` to drop symmetry. -/
structure Has (k : ℕ) (s : ℝ) (f : X d → E) : Prop where
  per : Per k f
  cont (x : X d) : x ≠ 0 → ContinuousAt f x
  has (i : ℤ) : Torus.Has s (loc χ i f)

/-- ℓ² norm over a period. -/
def periodNorm (k : ℕ) (a : ℤ → ℝ) : ℝ :=
  √(∑ i ∈ Finset.range k, (a i)^2)

def hnorm (k : ℕ) (s : ℝ) (f : X d → E) : ℝ :=
  periodNorm k fun i => Torus.hnorm s (loc χ i f)

/-- Membership and norm bound. -/
def Bd (k : ℕ) (s : ℝ) (f : X d → E) (r : ℝ) : Prop :=
  Has k s f ∧ hnorm k s f ≤ r

/-- Uniformly bounded annulus norm (no symmetry). -/
def Ub (s : ℝ) (f : X d → E) (r : ℝ) : Prop :=
  ∀ i : ℤ, Torus.Bd s (loc χ i f) r

open MeasureTheory in
/-- Integral with scale-invariant density over a period. -/
def periodIntegral (k : ℕ) (f : X d → E) : E :=
  ∫ x in {x | len x ∈ Ico 1 (2^k)}, (len x ^ d)⁻¹ • f x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
