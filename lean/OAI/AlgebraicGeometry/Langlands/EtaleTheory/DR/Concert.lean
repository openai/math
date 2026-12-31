module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Ink
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Encore
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree

/-!
# De Rham output bundle for spine

The stronger statement `Concert` is used by Betti; `API` suffices for
comparison callers.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

class Concert : Prop extends API, Entree where
  encore (K : Type) [Field K] [IsAlgClosed K] : Encore (ink K).chern

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
