module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs

/-!
# Compactness and bounds per design

In the construction, estimates often use a compact set or bound that
comes from fixed layout, installation, etc. These sets and bounds can
depend on design parameters (e.g., choices **after** fixing exponents).
Then the active scale dominates every real-valued function of the design.

Here `o : ι → κ` maps an instance to its design / outer parameters.
-/

@[expose] public section

open Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.One

variable {ι κ : Type*} (l : Filter ι) (o : ι → κ) {E : Type*}

/-- The raw scale dominates design-dependent constants. -/
def Above (a : ι → ℝ) : Prop :=
  ∀ C : κ → ℝ, ∀ᶠ i in l, C (o i) < a i

/-- Bounded per design. -/
def OuterBound [Norm E] (x : ι → E) : Prop :=
  ∃ C : κ → ℝ, ∀ᶠ i in l, ‖x i‖ ≤ C (o i)

/-- Magnitude bounded above and away from zero per design. -/
def OuterUnit [Norm E] (x : ι → E) : Prop :=
  ∃ C : κ → ℝ, ∀ᶠ i in l, ‖x i‖ ≤ C (o i) ∧ 1 ≤ C (o i) * ‖x i‖

variable [TopologicalSpace E]

/-- Stays in a design-wise compact subset of a given region.
No requirement on designs not occurring (use empty compact there). -/
def OuterCompact (x : ι → E) (s : κ → Set E) : Prop :=
  ∃ K : κ → Set E, (∀ k, IsCompact (K k) ∧ K k ⊆ s k) ∧
    ∀ᶠ i in l, x i ∈ K (o i)

/-- Common special case with fixed region. -/
abbrev InCompact (x : ι → E) (s : Set E) : Prop :=
  OuterCompact l o x (fun _ => s)

end OAI.MathematicalPhysics.NewtonianGravity.One
