module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import Mathlib.Topology.Instances.AddCircle.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomKummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
# Brauer groups

The cohomological Brauer group; the Kummer sequence identifies
H² of roots of unity with its n-torsion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.CategoryTheory CategoryTheory Function

/-- Cohomological Brauer group. -/
abbrev Br (K : Type) [Field K] : Type := (unitsRep K).H 2


variable {F K L : Type} [Field F] [Field K] [Field L]

section
variable [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Restriction along a prolongation. -/
def Br.res : Br K →+ Br L :=
  ((unitsRep K).restH (GalAbs.restrict i) 2 ≫
    (unitsRep.along i).H 2).hom.toAddMonoidHom

lemma Br.res_apply (x : Br K) :
    Br.res i x =
      (unitsRep.along i).H 2 ((unitsRep K).restH (GalAbs.restrict i) 2 x) := rfl

end

namespace muRep

variable (n : ℕ)

section
variable [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Restriction on H² along a prolongation. -/
def res₂ : (muRep K n).H 2 →+ (muRep L n).H 2 :=
  ((muRep K n).restH (GalAbs.restrict i) 2 ≫
    (along n i).H 2).hom.toAddMonoidHom

lemma res₂_apply (x : (muRep K n).H 2) :
    res₂ n i x =
      (along n i).H 2 ((muRep K n).restH (GalAbs.restrict i) 2 x) := rfl

end

variable (K)

/-- Inclusion into the Brauer group. -/
def toBr : (muRep K n).H 2 →+ Br K :=
  ((toUnits K n).H 2).hom.toAddMonoidHom

lemma toBr_apply (x : (muRep K n).H 2) :
    toBr K n x = (toUnits K n).H 2 x := rfl

lemma toBr_res₂ {K : Type} [Field K] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (x : (muRep K n).H 2) :
    toBr L n (res₂ n i x) = Br.res i (toBr K n x) := by
  rw [res₂_apply, toBr_apply, Br.res_apply, toBr_apply,
    ← ConcreteCategory.comp_apply (along n i |>.H 2), ← CRep.Hom.H_comp,
    along_toUnits, CRep.Hom.H_comp, ConcreteCategory.comp_apply]
  apply congrArg (ConcreteCategory.hom ((unitsRep.along i).H 2))
  exact ConcreteCategory.congr_hom (CRep.restH_naturality (toUnits K n) _ 2) x

lemma toBr_inclusion {m n : ℕ} (h : m ∣ n) (x : (muRep K m).H 2) :
    toBr K n ((inclusion K h).H 2 x) = toBr K m x := by
  rw [toBr_apply, ← ConcreteCategory.comp_apply, ← CRep.Hom.H_comp,
    inclusion_toUnits, toBr_apply]

variable [NeZero n]

lemma toBr_injective : Injective (toBr K n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y, rfl⟩ := (((strictSES K n).exact₁ 1).ex x).mp hx
  have hy : y = 0 := (unitsRep K).h1Equiv.injective (Subsingleton.elim ..)
  rw [hy]
  exact map_zero _


lemma mem_range_toBr (x : Br K) :
    (∃ y, toBr K n y = x) ↔ n • x = 0 := by
  have he : CRep.Hom.H (n • 𝟙 (unitsRep K)) 2 = n • 𝟙 _ := by
    let U := unitsRep K
    let f := CRep.HFunctor ℤ (GalAbs K) 2
    change f.map (n • 𝟙 U) = n • 𝟙 (f.obj U)
    rw [f.map_nsmul, f.map_id]
  refine (((strictSES K n).exact₂ 2).ex x).symm.trans ?_
  rw [he]
  rfl

lemma nsmul_toBr (y : (muRep K n).H 2) :
    n • toBr K n y = 0 :=
  (mem_range_toBr ..).mp ⟨y, rfl⟩

end muRep

local notation "QZ" => AddCircle (1 : ℚ)

namespace Br

/-- Package of local invariant maps and global reciprocity. No normalization
chosen here; the construction will use explicit symbols. -/
structure BHN where
  inv (F : Type) [NontriviallyNormedField F] : Br F →+ QZ
  bijective_local (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    Bijective (inv F)
  res_local {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [LocalFld F] [LocalFld E] [NormedAlgebra F E] [FiniteDimensional F E]
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure E) (x : Br F) :
    inv E (res i x) = Module.finrank F E • inv F x
  arch {K : Type} [Field K] [NumberField K] [Places K] (v : IPlace K) :
    Injective (inv v.Completion) ∧
      ∀ t : QZ, (∃ x, inv v.Completion x = t) ↔
        (if v.localDegree = 1 then 2 • t = 0 else t = 0)
  injective_global {K : Type} [Field K] [NumberField K] [Places K]
    (r : Ref K) (x : Br K) :
    (∀ v : Place K, res (r v) x = 0) → x = 0
  finite_support {K : Type} [Field K] [NumberField K] [Places K]
    (r : Ref K) (x : Br K) :
    {v : Place K | res (r v) x ≠ 0}.Finite
  exact_global {K : Type} [Field K] [NumberField K] [Places K]
    (r : Ref K) (y : ∀ v : Place K, Br v.Completion) (hy : {v | y v ≠ 0}.Finite) :
    (∃ x, ∀ v, res (r v) x = y v) ↔ (∑ᶠ v : Place K, inv v.Completion (y v)) = 0
  res_independent {K L : Type} [Field K] [Field L] [Algebra K L]
    (i j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    res i = res j

end Br
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
