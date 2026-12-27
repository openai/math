module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BoundedAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochBoundedImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

/-- At a nonarchimedean local field, the maximal compact subgroup
is exactly the kernel of the toric log. -/
theorem mem_boundedOver_iff {K F : Type} [Field K] [NontriviallyNormedField F]
    [LocalFld F] [Algebra K F] {A B : GS K} [A.IsAV] [B.IsAV]
    {ι : Type} [Finite ι] (P : Biext A B) (q : ι → B.pts K) (x) :
    x ∈ (P.bloch q).boundedOver F ↔ P.blochLog q (algebraMap K F) x = 0 := by
  exact P.mem_boundedOver_iff_impl q x

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
