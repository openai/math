module

public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Affine space as total of a free module -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.AffSpace
open _root_.CategoryTheory

section
variable {k : Type} [CommRing k] (X : Space k) (ι : Type)

def fromTotal : (QC.free X ι).total ⟶ AffSpace X ι where
  app p := (p.1, fun i => (p.2 : ι →₀ _) i)
  naturality _ _ := rfl

lemma fromTotal_π : fromTotal X ι ≫ π X ι = (QC.free X ι).totalProj := rfl

instance [Finite ι] : IsIso (fromTotal X ι) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · rintro ⟨x,v⟩ ⟨y,w⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    exact congrArg (Sigma.mk _) (Finsupp.ext (congrFun (congrArg Prod.snd h)))
  · rintro ⟨x,v⟩
    exact ⟨⟨x,Finsupp.equivFunOnFinite.symm v⟩,Prod.ext rfl (Finsupp.equivFunOnFinite.apply_symm_apply v)⟩

end

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatBasic k] [TotalChowAPI k]

lemma bsmooth (X : Space k) (ι : Type) [Finite ι] :
    BSmooth (π X ι) (Nat.card ι) := by
  rw [← IsIso.inv_hom_id_assoc (fromTotal X ι) (π X ι),fromTotal_π, ← zero_add (Nat.card ι)]
  exact (OpenImm.of_isIso _).bsmooth.comp (QC.free_hasRank X ι).bsmooth

end OAI.NumberTheory.Langlands.AG.AffSpace
