module

public import OAI.NumberTheory.Langlands.AG.Carries
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs

/-!
# Closed immersions as support carriers
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k]

/-- Closed immersions model closed subsets. -/
class CarrierAPI : Prop where
  carries {X Y : Space k} {f : X ⟶ Y} : ClosedImm f → Carries f (Set.range (ptMap f))

alias ClosedImm.carries := CarrierAPI.carries

end OAI.NumberTheory.Langlands.AG
