module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open CategoryTheory

local notation "bb" => algebraMap ℚ (AlgebraicClosure ℚ)

def Twin (E T : EC ℚ) : Prop :=
  Nonempty (E.toGS.bc bb ≅ T.toGS.bc bb)

def HasPeer (E : EC ℚ) : Prop :=
  ∃ T, E.Twin T ∧ T.rank = 0

variable {E T U : EC ℚ}

lemma Twin.refl (E : EC ℚ) : E.Twin E :=
  ⟨.refl _⟩

lemma Twin.symm (h : E.Twin T) : T.Twin E :=
  Nonempty.map Iso.symm h

lemma Twin.trans (h : E.Twin T) (k : T.Twin U) : E.Twin U := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := k
  exact ⟨i ≪≫ j⟩

lemma Twin.geom (h : E.Twin T) : E.GeomIsogenous T.toGS := by
  obtain ⟨i⟩ := h
  exact GS.Isogenous.of_iso i

lemma hasPeer_zero (h : E.rank = 0) : E.HasPeer :=
  ⟨E,.refl _,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
