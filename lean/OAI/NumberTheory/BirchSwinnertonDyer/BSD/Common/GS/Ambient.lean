module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AmbientDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AmbientImpl

/-!
# Existence of ambient for split semi-abelian variety
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

private noncomputable def choiceAmbient [FiniteDimensional k K] [CharZero k]
    (G : GS K) [G.IsSplitSemiAV] :
    {a : Ambient k G // a.IsUniversal} := by
  exact normAmbient k G

variable [FiniteDimensional k K] [CharZero k]

noncomputable def ambient (G : GS K) [G.IsSplitSemiAV] : Ambient k G :=
  (choiceAmbient k G).val

theorem ambient_universal {G : GS K} [G.IsSplitSemiAV] {Y : GS k} [Y.IsSplitSemiAV]
    (f : G ⟶ Y.bc (algebraMap k K)) :
    ∃! g : (G.ambient k).Y ⟶ Y, (G.ambient k).u ≫ g.bc _ = f :=
  (choiceAmbient k G).property f

theorem exists_ambient_map {G H : GS K} [G.IsSplitSemiAV] [H.IsSplitSemiAV] (f : G ⟶ H) :
    ∃ g : (G.ambient k).Y ⟶ (H.ambient k).Y,
      (G.ambient k).u ≫ g.bc _ = f ≫ (H.ambient k).u :=
  (ambient_universal k (f ≫ (H.ambient k).u)).exists

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
