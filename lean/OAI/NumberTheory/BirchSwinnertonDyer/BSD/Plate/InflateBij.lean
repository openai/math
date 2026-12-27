module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.InflateSing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite

/-!
# Coefficient comparison isomorphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

variable (K : Type) [Field K] [CharZero K]

theorem Dia.FiniteType.inflate_bijective {S : Dia TopCat.{0}} (h : S.FiniteType) :
    Bijective (S.inflate K) := by
  exact ⟨S.inflate_injective K, LinearMap.range_eq_top.mp (top_unique
    ((h.extB_bc (algebraMap ℚ K) (field_flat _)).span.ge.trans
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x => ⟨_,S.inflate_emb K x⟩))))⟩

theorem Dia.inflate_bijective (D : Dia (QP R)) (a : R →+* ℂ) :
    Bijective ((D.pt a).inflate K) := by
  exact Dia.FiniteType.inflate_bijective K (fun i => (D.X i).finiteType_pt a)

theorem Dia.inflateN_bijective (D : Dia (QP R)) (a : R →+* ℂ) (i) :
    Bijective ((D.pt a).inflateN K i) :=
  ⟨Dia.inflateN_injective .., Dia.inflateN_surjective_of _ _ (D.inflate_bijective K a).2 i⟩

theorem QP.inflate_bijective (X : QP R) (a : R →+* ℂ) :
    Bijective (inflate (X.pt a) K) :=
  (Dia.of X).inflate_bijective K a

theorem QP.inflateN_bijective (X : QP R) (a : R →+* ℂ) (i) :
    Bijective (inflateN (X.pt a) K i) :=
  ⟨inflateN_injective .., inflateN_surjective_of _ _ (X.inflate_bijective K a).2 i⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
