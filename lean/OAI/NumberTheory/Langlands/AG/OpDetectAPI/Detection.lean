module

public import OAI.NumberTheory.Langlands.AG.ChowBasic
public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Detection in nonpositive degree
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)]

class OpDetectAPI : Prop where
  neg {X : Space k} {α : A X} {i : ℤ} : α.HasDegree i → i < 0 → α = 0
  zero [IsAlgClosed k] {X : Space k} {α : A X} : α.HasDegree 0 →
    (∀ x : pt k ⟶ X, A.pull x α = 0) → α = 0

end OAI.NumberTheory.Langlands.AG
