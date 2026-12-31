module

public import OAI.NumberTheory.Langlands.DG.DGVertex
import OAI.NumberTheory.Langlands.DG.Diag.Stable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Stability of diagram categories by levelwise strict cones and shifts. -/
instance (K : Shape) (D : DGCat) [Stable D] : Stable (K ⤇ D) :=
  Diag.stable_diag K D

end OAI.NumberTheory.Langlands.DG
