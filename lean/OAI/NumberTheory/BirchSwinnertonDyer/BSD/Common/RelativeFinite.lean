module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults

/-!
# Finiteness of Sha

Kept separate to ensure no circularity in the proof of finiteness.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem AV.sha_finite (A : AV K) : Finite A.Sha := by
  exact P4.Relative.sha_finite_numberField A

instance GS.finiteSha (G : GS K) [h : G.IsAV] : Finite G.Sha :=
  AV.sha_finite ⟨G,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
