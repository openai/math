module

public import OAI.NumberTheory.Langlands.AG.Cup.Detailed
public import OAI.NumberTheory.Langlands.AG.Cup.SplitAPI.Split
public import OAI.NumberTheory.Langlands.AG.Cup.Base
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.Chern
import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Diagonal
import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Termination
import OAI.NumberTheory.Langlands.AG.Cup.Recipe.Swap

/-!
# Construction of intersection theory

Consult `Cup.Closure` for activated instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup

open Recipe

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]

/-- Intersection numbers from masses. -/
theorem construction [ChartDimAPI k] [ECyAPI k] [CycleAPI k] [FlatAPI k]
    [EulerAPI k] [CarrierAPI k] [ChernAPI k] [EulerOnAPI k] [ECyEulerAPI k]
    [SplitAPI k] [DegreeBaseAPI k] : API k ∧ Detailed k := by
  have : Kit k := by constructor <;> infer_instance
  exact diagonal fun a v w h ↦ Couple.swap ⟨a,v,w,h⟩ dances

end Cup
end OAI.NumberTheory.Langlands.AG
