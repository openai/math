module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.Analysis.Normed.Algebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import Mathlib.Analysis.Normed.Algebra.Ultra

/-!
# Potential splitting of tori
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter

open CategoryTheory

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (Ω : Type) [NontriviallyNormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω]

private lemma torus (T : GS F) [h : T.IsTorus] :
    ∃ (E : IntermediateField F Ω),
      FiniteDimensional F E ∧ IsGalois F E ∧ (T.bc (algebraMap F E)).IsSplitTorus := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨n,⟨e⟩⟩ := h.geometric_split (algebraMap F Ω)
  let S := GS.splitTorus F (Fin n)
  obtain ⟨K,hK,g,hg⟩ :=
    GS.exists_hom_finite_base (X:=T) (Y:=S) (L:=Ω) e.hom
  have : IsIso (g.bc (algebraMap K Ω)) := by
    change IsIso (GS.NatHom.extendOver g Ω)
    rw [hg]
    infer_instance
  have := GS.isIso_of_bc g (algebraMap K Ω)
  have hs : (T.bc (algebraMap F K)).Split := ⟨n,⟨asIso g⟩⟩
  exact ⟨IntermediateField.normalClosure F K Ω, inferInstance, inferInstance,
    .of_split _ (hs.bc (IntermediateField.inclusion K.le_normalClosure).toRingHom)⟩

private lemma inside (G : GS F) [h : G.IsSemiAV] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      IsGalois F E ∧ (G.bc (algebraMap F E)).IsSplitSemiAV := by
  obtain ⟨T,A,i,p,hT,hex⟩ := h.exists_extension
  obtain ⟨E,hE,gal,split⟩ := torus Ω T
  have hloc : LocalFld E :=
    { toCharZero := charZero_of_injective_algebraMap (algebraMap F E).injective
      toProperSpace := FiniteDimensional.proper F E
      toIsUltrametricDist := IsUltrametricDist.of_normedAlgebra F }
  exact ⟨E,hE,hloc,gal,.of_extension _ _ (A.bc _) (hex.bc _)⟩

public lemma potential_split (G : GS F) [G.IsSemiAV] :
    ∃ (E : IntermediateField F Ω) (_ : FiniteDimensional F E) (_ : LocalFld E),
      (G.bc (algebraMap F E)).IsSplitSemiAV := by
  obtain ⟨E,hE,loc,-,s⟩ := inside Ω G
  exact ⟨E,hE,loc,s⟩

open scoped LocalNorm in
public lemma exists_extension (G : GS F) [G.IsSemiAV] :
    ∃ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra F E) (_ : LocalFld E),
      FiniteDimensional F E ∧ IsGalois F E ∧ (G.bc (algebraMap F E)).IsSplitSemiAV := by
  let : NontriviallyNormedField (AlgebraicClosure F) :=
    { non_trivial := by
        obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm F
        exact ⟨algebraMap F _ a, by rwa [norm_algebraMap']⟩ }
  obtain ⟨E,hE,loc,gal,s⟩ := inside (AlgebraicClosure F) G
  exact ⟨E,inferInstance,inferInstance,loc,hE,gal,s⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Splitter
