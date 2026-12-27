module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence.Dawn.Finish


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

public theorem Block.exists {K : Type} [Fintype K] {P : K → Pencil}
    (hg : ∀ k, (P k).IsGeom)
    {u : Factorial} (t : TilePackage.{0} u P)
    (z : Ribbon) (I : Type) [Fintype I] [Nonempty I] :
    Nonempty (Block P z I (Quartet.of (t.T.wire 1).square)) := by
  exact (Sequence.Dawn.exists_goal (I := I) (Seed.exists t hg).some z).elim fun b _ => ⟨b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
