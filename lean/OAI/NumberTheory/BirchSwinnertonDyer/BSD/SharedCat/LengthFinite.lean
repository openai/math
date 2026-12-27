module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.LenFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
public import Mathlib.Basic.ENNReal.Real

/-!
# Finite-length objects

`LengthInf.Fin C` is the full subcategory, with standard real length.
In the case of an extended len `L` not necessarily faithful, `L.Fin` has
a (not necessarily faithful) real length `L.finLen`.

See `FullSubcategory` for the subobject order isomorphism and other API.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Len

section OfReal
variable (L : Len C ℝ)

/-- Real length as extended length. -/
def ofReal : Len C ℝ≥0∞ :=
  L.map ENNReal.ofReal ENNReal.ofReal_zero (fun _ => bot_le)
    (fun _ _ => ENNReal.ofReal_add (L.len_nonneg _) (L.len_nonneg _))

@[simp] theorem ofReal_apply (X) : L.ofReal X = ENNReal.ofReal (L X) := rfl

theorem faithful_ofReal (h : L.Faithful) : L.ofReal.Faithful := by
  intro X hX
  rw [ofReal_apply, ENNReal.ofReal_eq_zero] at hX
  exact h (hX.antisymm (L.len_nonneg X))

end OfReal

variable (L : Len C ℝ≥0∞)

/-- From extended to real, if all objects have finite length. -/
def toReal (h : ∀ X, L X ≠ ∞) : Len C ℝ :=
  L.map ENNReal.toReal ENNReal.toReal_zero (fun _ => ENNReal.toReal_nonneg)
    (fun _ _ => ENNReal.toReal_add (h _) (h _))

@[simp] theorem toReal_apply (h : ∀ X, L X ≠ ∞) (X) :
    L.toReal h X = (L X).toReal := rfl

theorem faithful_toReal (h : ∀ X, L X ≠ ∞) (hL : L.Faithful) :
    (L.toReal h).Faithful := by
  intro X hX
  rw [toReal_apply, ENNReal.toReal_eq_zero_iff] at hX
  exact hL (hX.resolve_right (h X))

/-- Object property: length is finite. -/
def finite : ObjectProperty C := fun X => L X ≠ ∞

theorem finite_iff (X) : L.finite X ↔ L X ≠ ∞ := Iff.rfl

open scoped ZeroObject in
instance : L.finite.IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, by rw [finite_iff, len_zero]; exact ENNReal.zero_ne_top⟩
  prop_of_mono f _ h := ne_top_of_le_ne_top h (L.len_le_of_mono f)
  prop_of_epi f _ h := ne_top_of_le_ne_top h (L.len_le_of_epi f)
  prop_X₂_of_shortExact h h₁ h₂ := by
    rw [finite_iff, L.len_shortExact h]
    exact ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩

/-- Full subcategory of finite-length objects. -/
abbrev Fin := L.finite.FullSubcategory

/-- Length as a real on the finite-length subcategory. -/
def finLen : Len L.Fin ℝ :=
  (L.precomp L.finite.ι).toReal (fun X => X.property)

theorem faithful_finLen (hL : L.Faithful) : L.finLen.Faithful :=
  (L.precomp L.finite.ι).faithful_toReal _ (L.faithful_precomp _ hL)

theorem finLen_apply (X : L.Fin) : L.finLen X = (L X.obj).toReal := rfl

theorem ofReal_finLen (X : L.Fin) : ENNReal.ofReal (L.finLen X) = L X.obj :=
  ENNReal.ofReal_toReal X.property

theorem ofReal_finLen_rk {X Y : L.Fin} (f : X ⟶ Y) :
    ENNReal.ofReal (L.finLen.rk f) = L.rk f.hom :=
  (L.ofReal_finLen (imageSubobject f)).trans (L.rk_map L.finite.ι f).symm

theorem ofReal_finLen_size {X : L.Fin} (S : Subobject X) :
    ENNReal.ofReal (L.finLen.size S) = L.size S.ambient :=
  (L.ofReal_finLen S).trans (L.size_fmap L.finite.ι S).symm

theorem ofReal_finLen_defect {X : L.Fin} (S T : Subobject X) :
    ENNReal.ofReal (L.finLen.defect S T) = L.defect S.ambient T.ambient :=
  (L.ofReal_finLen (T.grade S)).trans (L.defect_fmap L.finite.ι S T).symm

end Len

namespace LengthInf

variable (C) [LengthInf C]

/-- The property of having finite extended length. -/
abbrev finite := (LengthInf.std C).finite

theorem finite_iff (X) : finite C X ↔ elen X ≠ ∞ := Iff.rfl

/-- Full subcategory of finite-length objects, with real length. -/
abbrev Fin := (LengthInf.std C).Fin

instance : Length (Fin C) :=
  .ofLen _ ((LengthInf.std C).faithful_finLen LengthInf.faithful)

/-- Inclusion of the finite-length subcategory. -/
abbrev incl : Fin C ⥤ C := (finite C).ι

variable {C}
variable {X Y : Fin C}

theorem elen_ne_top (X : Fin C) : elen X.obj ≠ ∞ := X.property

theorem len_fin (X : Fin C) : len X = (elen X.obj).toReal := rfl

theorem ofReal_len (X : Fin C) : ENNReal.ofReal (len X) = elen X.obj :=
  (LengthInf.std C).ofReal_finLen X

theorem ofReal_rk (f : X ⟶ Y) : ENNReal.ofReal (rk f) = erk f.hom :=
  (LengthInf.std C).ofReal_finLen_rk f

theorem rk_fin (f : X ⟶ Y) : rk f = (erk f.hom).toReal := by
  rw [← ofReal_rk, ENNReal.toReal_ofReal (rk_nonneg _)]

theorem ofReal_size (S : Subobject X) : ENNReal.ofReal (size S) = esize S.ambient :=
  (LengthInf.std C).ofReal_finLen_size S

theorem size_fin (S : Subobject X) : size S = (esize S.ambient).toReal := by
  rw [← ofReal_size, ENNReal.toReal_ofReal (size_nonneg _)]

theorem ofReal_dirDist (S T : Subobject X) :
    ENNReal.ofReal (dirDist S T) = edefect S.ambient T.ambient := by
  rw [dirDist_eq_defect]
  exact (LengthInf.std C).ofReal_finLen_defect S T

theorem dirDist_fin (S T : Subobject X) :
    dirDist S T = (edefect S.ambient T.ambient).toReal := by
  rw [← ofReal_dirDist, ENNReal.toReal_ofReal (dirDist_nonneg _ _)]

end LengthInf

/-- View all lengths as extended. Not a default instance to avoid diamonds. -/
@[instance_reducible]
def Length.toInf (C : Type u) [Category.{v} C] [Abelian C] [Length C] : LengthInf C :=
  ⟨_, (Length.std C).faithful_ofReal Length.faithful⟩

/-- Equip with real length if all lengths are finite. -/
@[instance_reducible]
def LengthInf.toReal [LengthInf C] (h : ∀ X : C, elen X ≠ ∞) : Length C :=
  .ofLen _ ((LengthInf.std C).faithful_toReal h LengthInf.faithful)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
