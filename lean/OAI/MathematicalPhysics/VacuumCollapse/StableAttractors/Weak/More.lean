module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd

/-!
# Additional weak-distribution operations

Mollification is used both for producing initial representatives and improving
them to attain the intrinsic wavefront set. We use a test kernel (`mtest`) cutoff
on the distribution side, so it does not need to know the location of the
distributional support.

For families on product domains, mollify on a common spatial domain.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open MeasureTheory

open Filter Topology

variable {E V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact cutoff exhaustion. -/
def exhaust (D : Set E) : ℕ → E → ℝ :=
  Classical.epsilon fun χ =>
    (∀ n, Test D (χ n)) ∧
    ∀ S, IsCompact S → S ⊆ interior D → ∀ᶠ n in atTop, ∀ x ∈ S, χ n x = 1

section
variable [MeasureSpace E]

variable (E) in
/-- Compact smooth approximate unit. -/
def kernel (n : ℕ) : E → ℝ :=
  Classical.epsilon fun ρ =>
    Test (Metric.ball 0 (1/(n+1))) ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1

def mtest (D : Set E) (n : ℕ) (x y : E) : ℝ :=
  exhaust D n y * kernel E n (x-y)

/-- Sequence of mollifications of a distribution, given by its action on tests. -/
def moll (D : Set E) (L : (E → ℝ) → V) : 𝒲 (E → V) :=
  fun x => L (mtest D Tick.n x)

end

section
variable {ι A : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linearity on tests; as with the rest of this API we use predicates on
unbundled functions (don't care about the value of this function off tests). -/
structure TestLinear (D : Set E) (L : (E → V) → W) : Prop where
  add {φ ψ} : Test D φ → Test D ψ → L (φ + ψ) = L φ + L ψ
  smul {φ} : Test D φ → ∀ r : ℝ, L (r • φ) = r • L φ

variable [Axes E ι]

/-- Uniform family bound on tests supported in a given set. -/
def Equibounded (S : Set E) (L : A → (E → V) → W) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ ⦃φ⦄, Test S φ → ∀ ⦃r⦄, CBd m φ r →
    ∀ a, ‖L a φ‖ ≤ C * r

/-- A distribution, presented by its test action. Linearity and finite-order estimates
on tests supported in each compact subset of `D`. -/
structure Action (D : Set E) (L : (E → V) → W) : Prop extends TestLinear D L where
  bd {S} : IsCompact S → S ⊆ D → Equibounded S (fun _ : Unit => L)

end

variable [MeasureSpace E] [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- Pair with a complex-valued test function. -/
def cPair [NormedSpace ℂ V] (u : 𝒲 (E → V)) (φ : E → ℂ) : V :=
  wlim (∫ x, φ x • u x)

/-- Pair with an operator-valued test function. -/
def opPair [NormedSpace ℝ V] [NormedSpace ℝ W] (u : 𝒲 (E → V))
    (φ : E → V →L[ℝ] W) : W :=
  wlim (∫ x, φ x (u x))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
