module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Drum.TubeDrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import Mathlib.Tactic.FinCases
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Uniform size comparisons for far weights
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra

variable {d : Drum} (l : Level) (z : ∀ [UIdx], d.zone.Loc)

public lemma weight_x (z : ∀ [UIdx], d.zone.Loc) :
    Ev (0 < x z) ∧ (x z ≲ 1) :=
  ⟨.of_forall (d.good.x_pos z.property), by
    have : Ev (0 < x z ∧ x z < 2) := .of_forall ⟨d.good.x_pos z.property, d.good.x_lt z.property⟩
    ugrow [this]⟩

public lemma weight_level : Ev (1 ≤ l.weight (z.val 0)) :=
  .of_forall (l.one_le_weight z.property.1.1)

public lemma weight_far_pos : Ev (0 < farWeight l z) :=
  .of_forall (farWeight_pos l (d.good.x_pos z.property) z.property.1.1)

public lemma weight_deep :
    Ev (deepWeight l z = l.weight (z.val 0)^2 * x z ^ (1/8 : ℝ)) :=
  .of_forall (by intro i; rw [deepWeight, Level.weight_sq l z.property.1.1])

public lemma weight_transport :
    Ev (transportWeight l z = farWeight l z / x z ^ 2) :=
  .of_forall rfl

private lemma weight_far :
    (l.weight (z.val 0)^2 * x z ^ (15/4 : ℝ) ≲ farWeight l z) ∧
    (farWeight l z ≲ l.weight (z.val 0)^2 * x z ^ (9/4 : ℝ)) := by
  have ht : Ev (0 ≤ z.val 0) := .of_forall z.property.1.1
  unfold Level.weight farWeight
  fin_cases l <;> simp only [Level.expo] <;> ugrow [weight_x z, ht]

public lemma weight_far_lower :
    l.weight (z.val 0)^2 * x z ^ (15/4 : ℝ) ≲ farWeight l z :=
  (weight_far l z).1

public lemma weight_far_upper :
    farWeight l z ≲ l.weight (z.val 0)^2 * x z ^ (9/4 : ℝ) :=
  (weight_far l z).2

/-- Uniform facts for `ugrow [weight_facts l z]`. For speed use individual lemmas. -/
public lemma weight_facts :
    Ev (0 < x z) ∧ (x z ≲ 1) ∧
    Ev (1 ≤ l.weight (z.val 0)) ∧
    Ev (0 < farWeight l z) ∧
    (l.weight (z.val 0)^2 * x z ^ (15/4 : ℝ) ≲ farWeight l z) ∧
    (farWeight l z ≲ l.weight (z.val 0)^2 * x z ^ (9/4 : ℝ)) ∧
    Ev (transportWeight l z = farWeight l z / x z ^ 2) ∧
    Ev (deepWeight l z = l.weight (z.val 0)^2 * x z ^ (1/8 : ℝ)) :=
  ⟨(weight_x z).1, (weight_x z).2, weight_level _ _, weight_far_pos _ _,
    weight_far_lower _ _, weight_far_upper _ _, weight_transport _ _, weight_deep _ _⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
