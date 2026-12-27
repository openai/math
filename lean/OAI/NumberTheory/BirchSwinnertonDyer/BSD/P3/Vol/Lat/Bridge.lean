module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Graph
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost

/-!
# Lattices as a full subcategory of the rational category
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

namespace Lat

open QForm

variable {X Y Z : Lat P}

def Hom.toQ (f : X ⟶ Y) : X.toQ ⟶ Y.toQ := f.exists_homQ.choose

@[simp] lemma archMap_toQ (f : X ⟶ Y) : archMap f.toQ = f.arch.hom := f.exists_homQ.choose_spec

lemma toQ_injective : Function.Injective (fun f : X ⟶ Y => f.toQ) := by
  intro f g h
  apply hom_ext
  apply Ban.hom_ext
  change f.toQ = g.toQ at h
  rw [← archMap_toQ, ← archMap_toQ, h]

variable (P) in
@[instance_reducible]
def toQFunctor : Lat P ⥤ QForm P where
  obj := toQ
  map f := f.toQ
  map_id X := archMap_injective (by simp)
  map_comp f g := archMap_injective (by simp)

instance : (toQFunctor P).Faithful where
  map_injective h := toQ_injective h

instance : (toQFunctor P).Additive where
  map_add {X Y f g} := by
    change (f + g).toQ = f.toQ + g.toQ
    exact archMap_injective (by simp)

-- Automatic linearity
lemma linear (X Y : Lat P) (f : X.arch.obj ⟶ Y.arch.obj) :
    X.arch.scalar.Inter Y.arch.scalar f := by
  exact Ban.linear f

def fromQ (g : X.toQ ⟶ Y.toQ) : X ⟶ Y where
  arch := ⟨archMap g, linear X Y _⟩
  rational := rational_of_homQ _ _ _ g rfl

@[simp] lemma fromQ_arch_hom (g : X.toQ ⟶ Y.toQ) : (fromQ g).arch.hom = archMap g := rfl

@[simp] lemma toQ_fromQ (g : X.toQ ⟶ Y.toQ) : (fromQ g).toQ = g :=
  archMap_injective (archMap_toQ _)

@[simp] lemma fromQ_toQ (f : X ⟶ Y) : fromQ f.toQ = f :=
  toQ_injective (toQ_fromQ _)

instance : (toQFunctor P).Full where
  map_surjective g := ⟨_, toQ_fromQ g⟩

@[simp] theorem toQFunctor_obj : (toQFunctor P).obj X = X.toQ := rfl

@[simp] theorem toQFunctor_map (f : X ⟶ Y) : (toQFunctor P).map f = Hom.toQ f := rfl

@[simp] theorem id_toQ :
    Hom.toQ (𝟙 X) = 𝟙 X.toQ :=
  (toQFunctor P).map_id ..

@[simp] theorem comp_toQ (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.toQ (f ≫ g) = Hom.toQ f ≫ Hom.toQ g :=
  (toQFunctor P).map_comp ..

@[simp] theorem zero_toQ :
    Hom.toQ (0 : X ⟶ Y) = 0 :=
  (toQFunctor P).map_zero ..

@[simp] theorem add_toQ (f g : X ⟶ Y) :
    Hom.toQ (f + g) = Hom.toQ f + Hom.toQ g :=
  (toQFunctor P).map_add ..

@[simp] theorem neg_toQ (f : X ⟶ Y) :
    Hom.toQ (-f) = -Hom.toQ f :=
  (toQFunctor P).map_neg ..

@[simp] theorem sub_toQ (f g : X ⟶ Y) :
    Hom.toQ (f - g) = Hom.toQ f - Hom.toQ g :=
  (toQFunctor P).map_sub ..

@[simp] theorem nsmul_toQ (f : X ⟶ Y) (n : ℕ) :
    Hom.toQ (n • f) = n • Hom.toQ f :=
  (toQFunctor P).map_nsmul ..

@[simp] theorem zsmul_toQ (f : X ⟶ Y) (n : ℤ) :
    Hom.toQ (n • f) = n • Hom.toQ f :=
  (toQFunctor P).map_zsmul ..

@[simp] theorem sum_toQ {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.toQ (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.toQ (f i) :=
  (toQFunctor P).map_sum ..

instance (f : X ⟶ Y) [IsIso f] : IsIso (Hom.toQ f) :=
  inferInstanceAs (IsIso ((toQFunctor P).map f))

@[simp] theorem inv_toQ (f : X ⟶ Y) [IsIso f] :
    Hom.toQ (inv f) = inv (Hom.toQ f) :=
  (toQFunctor P).map_inv ..

def isoQ (e : X ≅ Y) : X.toQ ≅ Y.toQ :=
  (toQFunctor P).mapIso e

@[simp] theorem isoQ_hom (e : X ≅ Y) :
    (isoQ e).hom = Hom.toQ e.hom := rfl

@[simp] theorem isoQ_inv (e : X ≅ Y) :
    (isoQ e).inv = Hom.toQ e.inv := rfl


@[simp] lemma homQ_form (f : X ⟶ Y) (hf : f.Integral) :
    Form.homQ (f.form hf) = f.toQ :=
  archMap_injective (Y := Y.toQ) (by simp)

lemma isIso_iff_isIso_toQ (f : X ⟶ Y) : IsIso f ↔ IsIso f.toQ :=
  (isIso_iff_of_reflects_iso f (toQFunctor P)).symm

instance (f : X ⟶ Y) : IsIso f.domLeft := by
  rw [isIso_iff_isIso_toQ, ← homQ_form f.domLeft f.integral_domLeft]
  exact f.isIso_domLeft_homQ

def Hom.generic (f : X ⟶ Y) : X.generic ⟶ Y.generic := genericMap f.toQ

@[simp] lemma genericMap_toQ (f : X ⟶ Y) : genericMap f.toQ = f.generic := rfl

lemma generic_injective : Function.Injective (fun f : X ⟶ Y => f.generic) :=
  genericMap_injective.comp toQ_injective

lemma generic_integral (f : X ⟶ Y) (hf : f.Integral) :
    f.generic = (Frac.functor none).map (f.disc hf) := by
  rw [← genericMap_toQ, ← homQ_form f hf, genericMap_homQ, form_srcMap]

@[reassoc] lemma toArch_naturality (f : X ⟶ Y) :
    f.generic ≫ Y.toArch = X.toArch ≫ f.arch.hom := by
  rw [← archMap_toQ]
  exact QForm.toArch_naturality f.toQ

lemma isIso_generic_iff (f : X ⟶ Y) : IsIso f.generic ↔ IsIso f :=
  ((isIso_iff_isIso_toQ f).trans (QForm.isIso_iff _)).symm

variable (P) in
@[instance_reducible] def genericFunctor : Lat P ⥤ P.RAb :=
  { toQFunctor P ⋙ QForm.genericFunctor P with
    obj := generic
    map := Hom.generic }

instance : (genericFunctor P).Additive :=
  inferInstanceAs ((toQFunctor P ⋙ QForm.genericFunctor P).Additive)

instance : (genericFunctor P).Faithful where
  map_injective h := generic_injective h

@[simp] theorem genericFunctor_obj : (genericFunctor P).obj X = X.generic := rfl

@[simp] theorem genericFunctor_map (f : X ⟶ Y) : (genericFunctor P).map f = Hom.generic f := rfl

@[simp] theorem id_generic :
    Hom.generic (𝟙 X) = 𝟙 X.generic :=
  (genericFunctor P).map_id ..

@[simp] theorem comp_generic (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.generic (f ≫ g) = Hom.generic f ≫ Hom.generic g :=
  (genericFunctor P).map_comp ..

@[simp] theorem zero_generic :
    Hom.generic (0 : X ⟶ Y) = 0 :=
  (genericFunctor P).map_zero ..

@[simp] theorem add_generic (f g : X ⟶ Y) :
    Hom.generic (f + g) = Hom.generic f + Hom.generic g :=
  (genericFunctor P).map_add ..

@[simp] theorem neg_generic (f : X ⟶ Y) :
    Hom.generic (-f) = -Hom.generic f :=
  (genericFunctor P).map_neg ..

@[simp] theorem sub_generic (f g : X ⟶ Y) :
    Hom.generic (f - g) = Hom.generic f - Hom.generic g :=
  (genericFunctor P).map_sub ..

@[simp] theorem nsmul_generic (f : X ⟶ Y) (n : ℕ) :
    Hom.generic (n • f) = n • Hom.generic f :=
  (genericFunctor P).map_nsmul ..

@[simp] theorem zsmul_generic (f : X ⟶ Y) (n : ℤ) :
    Hom.generic (n • f) = n • Hom.generic f :=
  (genericFunctor P).map_zsmul ..

@[simp] theorem sum_generic {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.generic (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.generic (f i) :=
  (genericFunctor P).map_sum ..

instance (f : X ⟶ Y) [IsIso f] : IsIso (Hom.generic f) :=
  inferInstanceAs (IsIso ((genericFunctor P).map f))

@[simp] theorem inv_generic (f : X ⟶ Y) [IsIso f] :
    Hom.generic (inv f) = inv (Hom.generic f) :=
  (genericFunctor P).map_inv ..

def genericIso (e : X ≅ Y) : X.generic ≅ Y.generic :=
  (genericFunctor P).mapIso e

@[simp] theorem genericIso_hom (e : X ≅ Y) :
    (genericIso e).hom = Hom.generic e.hom := rfl

@[simp] theorem genericIso_inv (e : X ≅ Y) :
    (genericIso e).inv = Hom.generic e.inv := rfl

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
