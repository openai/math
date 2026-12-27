module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Dimension of a smooth group scheme over a field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Module

namespace BSD.Common.GS

variable {K L : Type} [Field K] [Field L] (G : GS K) [G.IsSmooth]

theorem topologicalKrullDim_eq (m : G.Model) :
    topologicalKrullDim m.obj.left = (Module.finrank K G.Lie : WithBot ℕ∞) := by
  exact Impl.topologicalKrullDim_eq G m

theorem finrank_lie : Module.finrank K G.Lie = G.dim := by
  unfold dim Sch.dim
  rw [G.topologicalKrullDim_eq]
  simp

@[simp] lemma dim_bc (f : K →+* L) : (G.bc f).dim = G.dim := by
  rw [← finrank_lie, ← finrank_lie, finrank_lie_bc]

theorem finrank_lieOver_eq [Algebra K L] :
    Module.finrank L (G.LieOver L) = G.dim := by
  rw [finrank_lieOver, finrank_lie]

variable {G} {H : GS K} [H.IsSmooth]

lemma dim_iso (e : G ≅ H) : G.dim = H.dim := by
  rw [← finrank_lie, ← finrank_lie]
  exact (lieEquiv e).finrank_eq

end BSD.Common.GS

namespace BSD.Common.AV

variable {K L : Type} [Field K] [Field L]

@[simp] lemma dim_bc (A : AV K) (f : K →+* L) : (A.bc f).dim = A.dim :=
  A.toGS.dim_bc f

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
