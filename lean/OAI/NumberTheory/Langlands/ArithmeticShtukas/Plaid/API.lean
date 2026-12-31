module

public import OAI.NumberTheory.Langlands.Jordan
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Grids on the offset group

Interface for polynomially fine, boundary-controlled grids.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open MeasureTheory Filter Topology
open scoped Pointwise

variable {A : Type*} [Group A] [TopologicalSpace A] [MeasurableSpace A] {μ : Measure A}

open Classical in
/-- The price of subdividing a fixed rectangle into tiles deciding both a fixed
partition `P` of offsets and the dynamic partition `t`. Allow errors in a thin
strip (costing little by offset volume). Everything has interior margins. -/
def Collar (Ω : Jordan μ) (t : ℕ → Finpartition Ω) : Prop :=
  ∀ P : Finpartition Ω, ∃ s : ℕ → Jordan μ, (∀ n, s n ≤ Ω) ∧
    Tendsto (fun n => μ.real (s n)) atTop (𝓝 0) ∧
    ∀ U V : Jordan μ, (closure (U : Set A))⁻¹ * closure (V : Set A) ⊆ interior (Ω : Set A) →
      ∃ k : ℕ, ∀ᶠ n in atTop, ∃ u : Finpartition U, ∃ v : Finpartition V,
        u.parts.card ≤ n ^ k ∧ v.parts.card ≤ n ^ k ∧
        ∀ X ∈ u.parts, ∀ Y ∈ v.parts,
          (closure (X : Set A))⁻¹ * closure (Y : Set A) ⊆ interior (s n : Set A) ∨
          ∃ Z ∈ (t n ⊓ P).parts, (closure (X : Set A))⁻¹ * closure (Y : Set A) ⊆
            interior (Z : Set A)

/-- Tags of positive measure, fast diameter modulus under compact conjugation. -/
def Fast (l : A → ℝ) {Ω : Jordan μ} (t : ℕ → Finpartition Ω) : Prop :=
  (∀ n, ∀ Z ∈ (t n).parts, 0 < μ.real Z) ∧
  ∀ T : Set A, IsCompact T → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ n, ∀ g ∈ T, ∀ Z ∈ (t n).parts, ∀ x ∈ Z, ∀ y ∈ Z,
      (n : ℝ)^4 * l (g⁻¹ * x * y⁻¹ * g) ≤ ε n

def Texture (l : A → ℝ) (μ : Measure A) : Prop :=
  IsOpen (connectedComponent (1 : A)) ∧
  ∀ r ∈ 𝓝 (1 : A), ∃ Ω : Jordan μ, IsCompact (Ω : Set A) ∧ (Ω : Set A) ∈ 𝓝 1 ∧
    ↑Ω ⊆ r ∧ ∃ t, Fast l t ∧ Collar Ω t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
