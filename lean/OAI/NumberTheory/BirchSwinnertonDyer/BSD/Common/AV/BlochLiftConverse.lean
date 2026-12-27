module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace AV

/-- Converse: existence of a lift to Bloch extensions implies
compatibility of the extension data. -/
theorem blochLift_compat {K : Type} [Field K] {A B : AV K}
    {ι κ : Type} [Fintype ι] [Finite κ]
    {q : ι → A.dual.pts K} {r : κ → B.dual.pts K}
    {M : Matrix κ ι ℤ} {f : A.Hom B} {u : A.bloch q ⟶ B.bloch r}
    (left : A.blochIncl q ≫ u = GS.torusMap K M ≫ B.blochIncl r)
    (right : u ≫ B.blochProj r = A.blochProj q ≫ f) (j) :
    (dualHom f).app (algebraMap K K) (r j) = ∑ i, M j i • q i := by
  exact A.poincare_complete.faithful.inj (.id K)
     ((dualHom_isAdjoint f).bloch_compat left right j)

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
