module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test
public import OAI.NumberTheory.Langlands.RankedDegree

/-! The data of a real chart. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise

/-- A raw chart; no energy hypothesis or upper semicontinuity required. -/
structure Chart (L : Type*) [CompleteLattice L] (ι : Type) [Fintype ι] where
  reg : L → Prop
  deg : L → Test ι →ₗ[ℝ] ℝ
  reg_bot : reg ⊥
  reg_top : reg ⊤
  reg_sup : ∀ {x y}, reg x → reg y → reg (x ⊔ y)
  reg_inf : ∀ {x y}, reg x → reg y → reg (x ⊓ y)
  deg_bot : deg ⊥ = 0
  deg_sym : ∀ {x}, reg x → ∀ X, deg x (sym X) = deg x X
  bounded : ∀ X ∈ tests ι, ∃ C : ℝ, ∀ x, reg x → deg x X ≤ C
  supermod : ∀ X ∈ tests ι, ∀ {x y}, reg x → reg y →
    deg x X + deg y X ≤ deg (x ⊔ y) X + deg (x ⊓ y) X

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

structure Models (P : L → Prop) (d : L → ℝ) (D : Degree L) : Prop where
  on : ∀ {x}, P x → D x = d x
  off : ∀ {x}, ¬ P x → D x = ⊥

namespace Chart

def d (c : Chart L ι) (X : Test ι) (x : L) : ℝ := c.deg x X

/-- Upper semicontinuity at all interior tests (with value −∞ off domain). -/
def Closed (c : Chart L ι) : Prop :=
  ∀ X ∈ interior (tests ι), ∃ D, Models c.reg (c.d X) D
