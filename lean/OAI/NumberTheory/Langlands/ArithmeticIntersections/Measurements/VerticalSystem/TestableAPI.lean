module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core

/-!
# Template compatibility for vertical upgrades

The uniform-license testability interface provided by vertical upgrades at time zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem

section
variable [VerticalSystem] {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N]

/-- Compatibility of a template reserve with vertical upgrades. -/
structure Compatible (c : LocalScene p N) (R : Template.Reserve c.frame c.reader) : Prop where
  law : R.Law
  testable_upgrade {M α : Type} [Finite M] (P : UpgradeProgram p M)
      (a : Apt N) (b : ℝ) (x : α → P.R → QpBar p) (h : ∃ C : ℝ, ∀ i j, ‖x i j‖ ≤ C) :
    R.Testable (Set.range (fun j i y => y = x i j)) (fun i => (upgrade c P a 0 (x i) b).val)

end

/-- At each sample, a single reserve licenses all polynomial upgrades.
Testability is required on bounded sets of polynomial parameters, using these
parameters as exact observations. -/
class TestableAPI [VerticalSystem] : Prop where
  exists_compatible {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] (c : LocalScene p N) :
    ∃ R, Compatible c R

export TestableAPI (exists_compatible)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem
