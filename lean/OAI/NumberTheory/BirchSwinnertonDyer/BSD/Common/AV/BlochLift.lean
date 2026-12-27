module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVBlochPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochHomExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochMatrix

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace AV

variable {K : Type} [Field K] {A B : AV K}
  {ι κ : Type} [Fintype ι] [Finite κ]
  (q : ι → A.dual.pts K) (r : κ → B.dual.pts K)
  (M : Matrix κ ι ℤ) (f : A.Hom B)
  (h : ∀ j, (dualHom f).app (algebraMap K K) (r j) = ∑ i, M j i • q i)

/-- Lifting a morphism to Bloch extensions given initial data. -/
def blochLift : A.bloch q ⟶ B.bloch r :=
  A.poincare.blochMatrix q M ≫ blochPull _ r f h

theorem blochLift_proj :
    blochLift q r M f h ≫ B.blochProj r = A.blochProj q ≫ f := rfl

theorem blochLift_incl :
    A.blochIncl q ≫ blochLift q r M f h = GS.torusMap K M ≫ B.blochIncl r := by
  unfold blochLift
  rw [← Category.assoc,A.poincare.blochMatrix_incl,Category.assoc,blochPull_incl]

include h in
theorem existsUnique_blochLift :
    ∃! u : A.bloch q ⟶ B.bloch r,
      A.blochIncl q ≫ u = GS.torusMap K M ≫ B.blochIncl r ∧ u ≫ B.blochProj r = A.blochProj q ≫ f := by
  refine ⟨blochLift q r M f h, ⟨blochLift_incl ..,blochLift_proj ..⟩, ?_⟩
  rintro v ⟨l,r⟩
  exact bloch_hom_ext (by rw [l,blochLift_incl]) (by rw [r,blochLift_proj])

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
