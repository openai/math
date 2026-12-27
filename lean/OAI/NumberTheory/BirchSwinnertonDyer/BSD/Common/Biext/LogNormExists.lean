module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNorm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Biext

variable {F : Type} [NormedField F] {A B : GS F} [A.IsAV] [B.IsAV] (P : Biext A B)

theorem existsUnique_isLogNorm : ∃! v, P.IsLogNorm v := by
  exact P.existsUnique_isLogNorm_impl

theorem isLogNorm_logAtBase : P.IsLogNorm P.logAtBase := by
  have h := P.existsUnique_isLogNorm.exists
  rw [logAtBase,_root_.dite_eq_left h]
  exact h.choose_spec

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
