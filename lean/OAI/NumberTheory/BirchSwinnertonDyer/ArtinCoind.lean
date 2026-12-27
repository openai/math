module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepArtinDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Coinduction of Artin representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace Representation
open _root_.Representation

variable {H G R V : Type*} [Group H] [Group G] [Semiring R]
    [AddCommMonoid V] [Module R V] (φ : H →* G) (ρ : Representation R H V)

lemma normalCore_le_ker_coind :
    (ρ.ker.map φ).normalCore ≤ (coind φ ρ).ker := by
  intro g hg
  change coind φ ρ g = 1
  ext f x
  change f.1 (x * g) = f.1 x
  obtain ⟨h, hh, hx⟩ := hg x
  change ρ h = 1 at hh
  rw [← inv_mul_cancel_right (x*g) x, ← hx, f.2, hh]
  rfl

lemma isOpen_ker_coind [TopologicalSpace H] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hφ : IsOpenMap φ) (h : IsOpen (ρ.ker : Set H)) :
    IsOpen ((coind φ ρ).ker : Set G) := by
  have h' : IsOpen ((ρ.ker.map φ : Subgroup G) : Set G) := hφ _ h
  have := (ρ.ker.map φ).quotient_finite_of_isOpen h'
  have : (ρ.ker.map φ).FiniteIndex :=
    Subgroup.finiteIndex_iff.mpr (Nat.card_pos.ne')
  apply Subgroup.isOpen_mono (normalCore_le_ker_coind _ _)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h'))

end Representation

namespace BSD.Common.ArtinRep

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L]

lemma restrict_finiteIndex (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    (GalAbs.restrict i).toMonoidHom.range.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr <| by
    rw [GalAbs.index_range_restrict]
    exact Module.finrank_pos.ne'

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (A : ArtinRep L)

/-- Coinduction for a chosen embedding of algebraic closures. -/
def coindWith : ArtinRep K where
  carrier := Representation.coindV (GalAbs.restrict i).toMonoidHom A.ρ
  ρ := Representation.coind _ _
  finite := by
    have := restrict_finiteIndex i
    infer_instance
  openKer := by
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    exact Representation.isOpen_ker_coind _ _ (GalAbs.restrict_isOpenEmbedding i).isOpenMap A.openKer

@[simp] lemma dim_coindWith :
    (A.coindWith i).dim = Module.finrank K L * A.dim := by
  have := restrict_finiteIndex i
  refine (Representation.finrank_coindV (GalAbs.restrict i).toMonoidHom A.ρ
    (GalAbs.restrict_injective i)).trans ?_
  rw [← GalAbs.index_range_restrict i]

@[simp] lemma invDim_coindWith : (A.coindWith i).invDim = A.invDim :=
  (Representation.coindInvariantsEquiv _ _).finrank_eq

variable (K)

/-- Coinduction using the default prolongation. -/
abbrev coind : ArtinRep K := A.coindWith (GalAbs.lift K L)

@[simp] lemma dim_coind : (A.coind K).dim = Module.finrank K L * A.dim :=
  dim_coindWith _ _

@[simp] lemma invDim_coind : (A.coind K).invDim = A.invDim :=
  invDim_coindWith _ _

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
