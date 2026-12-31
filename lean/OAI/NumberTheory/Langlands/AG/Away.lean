module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Localizations of commutative algebras
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

variable (S : Submonoid A)

/-- Localization, as a bundled algebra. -/
abbrev LocAlg : CommAlgCat.{0} k := CommAlgCat.of k (Localization S)

/-- Localization map. -/
def toLoc : A ⟶ LocAlg S :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization S))

lemma toLoc_apply (x : A) : toLoc S x = algebraMap A (LocAlg S) x := rfl

lemma isUnit_toLoc (x : S) : IsUnit (toLoc S (x : A)) :=
  IsLocalization.map_units (LocAlg S) x

instance : Epi (toLoc S) :=
  ⟨fun _ _ h => CommAlgCat.hom_ext (IsLocalization.algHom_ext S
    (congrArg (·.hom) h))⟩

/-- Universal property of localization. -/
def liftLoc (φ : A ⟶ B) (h : ∀ x : S, IsUnit (φ (x : A))) : LocAlg S ⟶ B :=
  CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := S) (f := φ.hom) h)

@[reassoc (attr := simp)]
lemma toLoc_liftLoc (φ : A ⟶ B) (h) :
    toLoc S ≫ liftLoc S φ h = φ := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact IsLocalization.lift_eq (g := φ.hom.toRingHom) h x


lemma exists_liftLoc (φ : A ⟶ B) (h : ∀ x : S, IsUnit (φ (x : A))) :
    ∃ ψ, toLoc S ≫ ψ = φ :=
  ⟨_, toLoc_liftLoc S φ h⟩

variable (s : A)

/-- Localization away from an element. -/
abbrev AwayAlg : CommAlgCat.{0} k := LocAlg (Submonoid.powers s)

/-- Localization map away from an element. -/
abbrev toAway : A ⟶ AwayAlg s :=
  toLoc (Submonoid.powers s)

lemma toAway_apply (x : A) : toAway s x = algebraMap A (AwayAlg s) x := rfl

lemma isUnit_toAway : IsUnit (toAway s s) :=
  IsLocalization.Away.algebraMap_isUnit (S := AwayAlg s) s

/-- Lift from localization away from s -/
def liftAway (φ : A ⟶ B) (h : IsUnit (φ s)) : AwayAlg s ⟶ B :=
  liftLoc _ φ (by
    rintro ⟨_, n, rfl⟩
    change IsUnit (φ.hom (s ^ n))
    rw [map_pow]
    exact h.pow n)

@[reassoc (attr := simp)]
lemma toAway_liftAway (φ : A ⟶ B) (h) : toAway s ≫ liftAway s φ h = φ :=
  toLoc_liftLoc _ _ _

lemma exists_liftAway (φ : A ⟶ B) (h : IsUnit (φ s)) :
    ∃ ψ, toAway s ≫ ψ = φ :=
  ⟨_, toAway_liftAway s φ h⟩

lemma isUnit_comp_toAway (ψ : AwayAlg s ⟶ B) : IsUnit ((toAway s ≫ ψ) s) :=
  (isUnit_toAway s).map ψ.hom

end OAI.NumberTheory.Langlands.AG
