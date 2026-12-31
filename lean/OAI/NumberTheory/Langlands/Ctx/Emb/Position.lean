module

public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.TensorCoherence

/-! # Port of a position embedding -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {α : Type*} {C : Ac} [Tensor C]

/-- Port induced by embedding of positions. -/
def Ctx.Emb.port {X Y : Ctx α} (e : X.Emb Y) (L : α → C) : Port (X.eval L) (Y.eval L) :=
  .mk _ (e.split.iso.coh L)

end OAI.NumberTheory.Langlands
