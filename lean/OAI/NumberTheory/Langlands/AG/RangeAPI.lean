module

public import OAI.NumberTheory.Langlands.AG.Palette
public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.Branch.Defs

/-!
# Finite palettes over branch maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

class RangeAPI (k : Type) [Field k] : Prop where
  colors {X Z : Space k} {f : Z ⟶ X} (hf : Branch f) (hx : PerfectQP X) (α : Type) [Finite α] :
    Charted (colors f α) ∧ MiniEtale (colors.proj f α)
  palette {X Z : Space k} {f : Z ⟶ X} (hf : Branch f) (hx : PerfectQP X) (α : Type) [Finite α] :
    Charted (palette f α) ∧ MiniEtale (palette.proj f α)

end OAI.NumberTheory.Langlands.AG
