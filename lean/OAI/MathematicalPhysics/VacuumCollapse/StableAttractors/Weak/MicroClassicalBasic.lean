module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Basic

/-!
# Classical distributional wavefront sets

For [V] I–J. Wavefront of representatives (`WF`, `PWF`) and intrinsic
wavefront (`IWF`, `IPWF`). The former calls for uniform estimates *before*
passage to the weak limit. This makes restriction/pushforward calculations
straightforward in terms of the smooth representatives. The latter comes
into its own when using an equation only known in the limit; one can choose
representatives computing the intrinsic wavefront set, locally.

Wavefront predicates exclude zero frequency and are symmetric (fields
treated as real, Fourier estimates tested with arbitrary phase shift).
The parametrized versions take wavefront only in the base (not parameter)
coordinates, but require estimates also on parameter derivatives and locally
uniform in parameters; and uniform over an arbitrary family (index type A).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open MeasureTheory

open Filter Topology

variable {E ι V P κ A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P κ]

def waveTest (φ : E → ℝ) (ξ : E) (t : ℝ) (y : E) : ℝ :=
  φ y * Real.cos (Axes.dot ξ y + t)

/-- How to read the test pairing. -/
inductive Reading
  | rep
  | weak

/-- Pairing as a sequence, even for the limit reading (constant sequence). -/
def Coeff (r : Reading) (u : 𝒲 (E → V)) (φ : E → ℝ) : 𝒲 V :=
  match r with
  | .rep => probe u φ
  | .weak => pair @u φ

/-- Rapid decay of the Fourier coefficients, measured by cosine moments with arbitrary
phase shift; frequencies in `k Γ` for growing `k`. The coefficients are measured
after multiplication by any fixed test in `D`. We require the same decay for each
fixed parameter derivative, always uniformly in the family index and parameter. -/
def Rapid (r : Reading) (u : A → 𝒲 (P × E → V)) (U : Set P) (D Γ : Set E) : Prop :=
  ∀ (w : List κ) (m : ℕ) (φ : E → ℝ), Test D φ → ∃ C, ∀ p ∈ U,
    ∀ η ∈ Γ, ∀ (k : ℝ), 1 ≤ k → ∀ (t : ℝ) (a : A) (i : ℕ),
      k ^ m * ‖seq (Coeff r (cut (u a) w p) (waveTest φ (k • η) t)) i‖ ≤ C

/-- Nonzero covector in the wavefront, i.e., no local rapid decay. Use near points
of validity (`PWAt`); then this notion has good calculus rules.
Note the covector `ξ` is only for the space variable `x`. -/
def Front (r : Reading) (u : A → 𝒲 (P × E → V)) (p : P) (x ξ : E) : Prop :=
  ξ ≠ 0 ∧ ¬∃ U ∈ 𝓝 p, ∃ D ∈ 𝓝 x, ∃ Γ ∈ 𝓝 ξ, Rapid r u U D Γ

/-- Wavefront of the representatives: absence at a nonzero covector requires
rapid decay uniform in sequence index. -/
abbrev PWF (u : A → 𝒲 (P × E → V)) := Front .rep u

/-- Intrinsic wavefront: tests the limiting distributions. -/
abbrev IPWF (u : A → 𝒲 (P × E → V)) := Front .weak u

/-- Specialization device for a single representative with no parameter dependence. -/
def dummy (u : 𝒲 (E → V)) : Unit → 𝒲 (ℝ × E → V) :=
  fun _ => fun z => u z.2

abbrev WF (u : 𝒲 (E → V)) := PWF (dummy u) 0

abbrev IWF (u : 𝒲 (E → V)) := IPWF (dummy u) 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
