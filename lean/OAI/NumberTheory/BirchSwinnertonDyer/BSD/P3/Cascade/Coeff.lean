module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits
open BSD.Common BSD.SharedCat
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {p : Nat.Primes}


variable (K S R)

/-- Discrete and admissible (finite, supported on S). -/
def gproperty : ObjectProperty (Domain K S R) :=
  Good S

/-- Category of finite coefficients. -/
abbrev EFin := (gproperty K S R).FullSubcategory

namespace EFin

/-- Forget finiteness. -/
abbrev incl := (gproperty K S R).ι

variable {K S R}

instance discrete (M : EFin K S R) : DiscreteTopology M.obj :=
  M.property.1

lemma adm (M : EFin K S R) : Admissible S M.obj :=
  M.property.2

instance finite (M : EFin K S R) : Finite M.obj :=
  (adm M).finite

variable (K S R)

/-- Repack as raw finite Galois module. -/
abbrev raw : EFin K S ℤ ⥤ Raw.FRep (GalS K S) where
  obj M := Raw.FRep.of M.obj
  map f := ⟨f.hom⟩

instance : (raw K S).Additive where
  map_add := by intros; rfl

/-- Forget scalars. As in `CRep.abFunctor`, this equips the canonical
ℤ-action; not definitionally identity if R is ℤ. -/
abbrev ab : EFin K S R ⥤ EFin K S ℤ where
  obj M := ⟨M.obj.ab, M.property⟩
  map f := ⟨f.hom.ab⟩

instance : (ab K S R).Additive where
  map_add := by intros; rfl

end EFin

variable {R S} (hp : p ∈ S)

include hp in
lemma good_mod (M : LRep p (GalS K S)) (n : ℕ) :
    Good S (M.obj.modPow n) :=
  ⟨inferInstance, KilledBy.admissible ModPow.nsmul_eq_zero ((SupportedOn.prime hp).pow _)⟩

/-- Precision. -/
abbrev red (n : ℕ) : LRep p (GalS K S) ⥤ EFin K S ℤ_[p] :=
  (gproperty K S ℤ_[p]).lift (LRep.modPow p (GalS K S) n) (fun M ↦ good_mod K hp M n)

instance (n : ℕ) : (red K hp n).Additive where
  map_add := by
    intros M N f g
    exact ObjectProperty.hom_ext _ (CRep.modPow_add f.hom g.hom n)

/-- Transition. -/
abbrev redMap {n m : ℕ} (t : m ≤ n) : red K hp n ⟶ red K hp m where
  app M := ⟨M.obj.modPowDesc t⟩
  naturality _ _ f := ObjectProperty.hom_ext _ (CRep.modPowDesc_natural f.hom t).symm

lemma redMap_refl (n : ℕ) : redMap K hp (le_refl n) = 𝟙 _ :=
  NatTrans.ext (funext fun M ↦ ObjectProperty.hom_ext _ (M.obj.modPowDesc_refl n))

lemma redMap_trans {n m k : ℕ} (s : k ≤ m) (t : m ≤ n) :
    redMap K hp (s.trans t) = redMap K hp t ≫ redMap K hp s :=
  NatTrans.ext (funext fun M ↦ ObjectProperty.hom_ext _ (M.obj.modPowDesc_comp s t).symm)

section Linear

variable {G : Type} [Group G] [TopologicalSpace G]

instance (n : ℕ) : (LRep.modPow p G n).Linear ℤ_[p] where
  map_smul := by
    intro X Y f r
    change CRep.Hom.modPow (r • f.hom) n = r • f.hom.modPow n
    refine CRep.hom_ext_modPow _ fun x ↦ ?_
    change _ = r • f.hom.modPow n _
    rw [CRep.map_modPow_mk, CRep.map_modPow_mk]
    exact (Y.obj.toModPow n).hom.map_smul r (f.hom x)

instance (n : ℕ) : (red K hp n).Linear ℤ_[p] where
  map_smul := by
    intros X Y f r
    exact ObjectProperty.hom_ext _ ((LRep.modPow p (GalS K S) n).map_smul r f)

end Linear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
