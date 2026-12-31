module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Splitting exact sequences (P1 `exist:split`, in Wire formulation)

Stable theorem interface.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Split

/-- A complete extension with complemented subobject lattices exists. -/
class Law : Prop where
  exists_extension {C : Ac.{0}} [Tensor C] [QLinear C]
    (S : WireSys C) [S.Independent] :
    ∃ T : WireSys C, Nonempty (S.Emb T) ∧ T.Independent ∧ T.Complete ∧
      ∀ X, ComplementedLattice (T.pred X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Split
