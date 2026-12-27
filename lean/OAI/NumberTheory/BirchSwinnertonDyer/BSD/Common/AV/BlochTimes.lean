module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AVBlochPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochHomExt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochPower

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace AV

variable {K : Type} [Field K] (A : AV K) {ι : Type} [Finite ι]
  (q : ι → A.dual.pts K) (n : ℕ)

abbrev blochPower : A.bloch q ⟶ A.bloch (n • q) :=
  A.poincare.blochPower q n

theorem blochPower_proj :
    A.blochPower q n ≫ A.blochProj _ = A.blochProj q := rfl

theorem blochPower_incl :
    A.blochIncl q ≫ A.blochPower q n = (n • 𝟙 _) ≫ A.blochIncl _ :=
  A.poincare.blochPower_incl q n

theorem blochPower_times :
    A.blochPower q n ≫ A.blochTimes q n = n • 𝟙 _ := by
  apply bloch_hom_ext
  · rw [← Category.assoc,blochPower_incl,Category.assoc,blochTimes_incl,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  · rw [Category.assoc,blochTimes_proj,← Category.assoc,blochPower_proj,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]

theorem blochTimes_power :
    A.blochTimes q n ≫ A.blochPower q n = n • 𝟙 _ := by
  apply bloch_hom_ext
  · rw [← Category.assoc,blochTimes_incl,blochPower_incl,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  · rw [Category.assoc,blochPower_proj,blochTimes_proj,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
