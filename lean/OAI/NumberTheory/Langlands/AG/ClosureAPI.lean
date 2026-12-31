module

public import OAI.NumberTheory.Langlands.AG.BranchAPI
import OAI.NumberTheory.Langlands.AG.Branch.AffineLift
import OAI.NumberTheory.Langlands.AG.Branch.Split.Separate
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.BranchFiniteMono

/-!
# Close BranchAPI (splitting and affine lift)
-/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

public theorem branchAPI (k : Type) [CommRing k] : BranchAPI k := by
  refine ⟨Branch.liftAffine, ?_⟩
  intro X A f h
  obtain ⟨B, u, et, surj, I, hI, s, partition, hs, mono⟩ :=
    Branch.Split.separate h.finiteMap.integralMap h.diagonal
  refine ⟨B, u, et, surj, I, hI, s, partition, hs, fun i => finiteMonoClosed ?_ (mono i)⟩
  exact ((openImm_onSet (hs i).isOpen).immersion.closedImm
    (by rw [range_ptMap_onSet]; exact (hs i).isClosed)).finiteMap.comp
      (h.finiteMap.pb_snd u)

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.Concrete
public section
attribute [scoped instance] branchAPI
end
end OAI.NumberTheory.Langlands.AG.Concrete
