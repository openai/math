module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.ECy
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

/-!
# Concrete data supporting étale cycles

Intended for closure modules; no laws assumed here.
Use `open scoped OAI.NumberTheory.Langlands.AG.Concrete` to bring into scope.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Concrete
open _root_.CategoryTheory

variable (k : Type) [Field k]

def ChartCondition [ChartChow k] : Prop :=
  (∀ {X Y : Space k} [Good Y] (f : X ⟶ Y), etPull f = (flatOp f).eval) ∧
  (∀ {X : Space k}, PerfectQP X → ∀ {n : ℤ}, DimLE X n →
    ∀ x : X.Pt, HasDim x n → ∀ {z}, z ∈ Cy.graded X n →
      topCoeff X x (Cy.classMap X z) = z x)

def ChartChoice (c : ChartChow k) : Prop :=
  letI := c
  ChartCondition k

opaque chartRoot :
    {c : ChartChow k // (∃ d, ChartChoice k d) → ChartChoice k c} := by
  have : Nonempty (ChartChow k) :=
    ⟨⟨fun _ => 0, fun _ _ => 0⟩⟩
  exact ⟨Classical.epsilon _, fun h => Classical.epsilon_spec h⟩

/-- Concrete choice of chart data (for closures). -/
scoped instance (priority := 100) chartChow : ChartChow k := (chartRoot k).val

theorem chartCondition (h : ∃ _ : ChartChow k, ChartCondition k) :
    ChartCondition k := (chartRoot k).property h

end OAI.NumberTheory.Langlands.AG.Concrete
