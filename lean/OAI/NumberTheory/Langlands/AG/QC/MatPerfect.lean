module

public import OAI.NumberTheory.Langlands.AG.FlatDefs
public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import OAI.NumberTheory.Langlands.PerfModuleDefs

/-!
# Matrix-perfect sheaves
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k}

/-- Sheaves which are perfect-modules when evaluated at flat points. -/
def QC.MatPerfect (M : QC X) : Prop :=
  ∀ ⦃A⦄ (x : X A), Flat (Space.ofPoint x) → PerfModule A (M.obj x)

end OAI.NumberTheory.Langlands.AG
