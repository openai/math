module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Abelian.FreydMitchell

/-!
# Elements in an abelian category

For any abelian category `C` we fix a full faithful exact functor `embedding C`
to modules over `R C`, using Freyd–Mitchell from Mathlib or a better embedding when
available. We use it **internally**
to permit element calculations: a morphism `f : X ⟶ Y` gives a linear map
`ap f : El X →ₗ[R C] El Y` on "elements". Conversely, *any* such linear map
defines a morphism via `ofEl`. To show `f = g`, try:

```
  apply ap_ext
  intro x
  simp -- distribute ap over compositions/addition/etc
```

In proofs this justifies diagram chases on elements with the usual rules for
**finite** additive constructions. Caveats:
* The elements are an aid for computations in the additive structure; they are
  not in general geometric elements, sections or stalks.
* This does NOT by itself let you compute infinitary limits, tensor products,
  Hom objects, or functors on elements. No compatibility between the choices
  in different categories should be assumed.
* `R C` need **not** be commutative.
* A submodule does **not** necessarily define a subobject.

By choice, we arrange preservation of all (Hom-universe-sized) limits if possible;
see `tries_limits`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.FM

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Whether we can arrange preservation of all limits in the Hom universe. -/
def CanPreserveLimits : Prop :=
  ∃ (T : Type (max u v)) (_ : Ring T) (F : C ⥤ ModuleCat.{max u v} T),
    F.Full ∧ F.Faithful ∧ PreservesFiniteColimits F ∧ PreservesLimitsOfSize.{v,v} F

/-- Our Freyd–Mitchell data (additional preservation if available). -/
structure EmbeddingData where
  ringType : Type (max u v)
  [ring : Ring ringType]
  F : C ⥤ ModuleCat.{max u v} ringType
  full : F.Full
  faithful : F.Faithful
  leftExact : PreservesFiniteLimits F
  rightExact : PreservesFiniteColimits F
  better : CanPreserveLimits C → PreservesLimitsOfSize.{v,v} F

/-- Our fixed embedding data. -/
opaque data : EmbeddingData C :=
  Classical.choice (by
    by_cases h : CanPreserveLimits C
    · obtain ⟨T, r, F, h₁, h₂, h₃, h₄⟩ := h
      exact ⟨⟨T, F, h₁, h₂, PreservesLimitsOfSize.preservesFiniteLimits F,
        h₃, fun _ => h₄⟩⟩
    · obtain ⟨T, r, F, h₁, h₂, h₃, h₄⟩ := Abelian.freyd_mitchell C
      exact ⟨⟨T, F, h₁, h₂, h₃, h₄, fun h' => (h h').elim⟩⟩)

/-- Ring for elements. -/
def R : Type (max u v) := (data C).ringType

instance : Ring (R C) := (data C).ring

/-- Freyd–Mitchell embedding. -/
def embedding : C ⥤ ModuleCat.{max u v} (R C) := (data C).F

instance : (embedding C).Full := (data C).full
instance : (embedding C).Faithful := (data C).faithful
instance : PreservesFiniteLimits (embedding C) := (data C).leftExact
instance : PreservesFiniteColimits (embedding C) := (data C).rightExact
instance : (embedding C).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Our choice arranges preservation of all limits (in the Hom universe)
if this is possible, as witnessed here by a `T` and `F`. -/
theorem tries_limits (T : Type (max u v)) [Ring T] (F : C ⥤ ModuleCat.{max u v} T)
    [F.Full] [F.Faithful] [PreservesFiniteColimits F] [PreservesLimitsOfSize.{v,v} F] :
    PreservesLimitsOfSize.{v,v} (embedding C) :=
  (data C).better ⟨T, inferInstance, F, inferInstance, inferInstance, inferInstance, inferInstance⟩

variable {C} {X Y Z : C}

/-- "Elements" of `X` in the Freyd–Mitchell embedding. -/
@[instance_reducible] def El (X : C) : Type (max u v) := (embedding C).obj X

instance : AddCommGroup (El X) := ((embedding C).obj X).isAddCommGroup
instance : Module (R C) (El X) := ((embedding C).obj X).isModule

/-- Action on elements. -/
def ap (f : X ⟶ Y) : El X →ₗ[R C] El Y :=
  ((embedding C).map f).hom

/-- Build a morphism by giving its action on elements. -/
def ofEl (f : El X →ₗ[R C] El Y) : X ⟶ Y :=
  (embedding C).preimage (ModuleCat.ofHom f)

lemma ap_injective : Function.Injective (ap (X := X) (Y := Y)) :=
  fun _ _ h => (embedding C).map_injective (ModuleCat.hom_ext h)

lemma ap_ext {f g : X ⟶ Y} (h : ∀ x, ap f x = ap g x) : f = g :=
  ap_injective (LinearMap.ext h)

lemma ap_ext_iff {f g : X ⟶ Y} : f = g ↔ ∀ x, ap f x = ap g x :=
  ⟨by rintro rfl; exact fun _ => rfl, ap_ext⟩

@[simp] lemma ap_ofEl (f : El X →ₗ[R C] El Y) : ap (ofEl f) = f := by
  rw [ap, ofEl, Functor.map_preimage]
  rfl

@[simp] lemma ofEl_ap (f : X ⟶ Y) : ofEl (ap f) = f :=
  ap_injective (ap_ofEl _)

@[simp] lemma ap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : El X) :
    ap (f ≫ g) x = ap g (ap f x) := by
  rw [ap, Functor.map_comp]
  rfl

@[simp] lemma ap_id (x : El X) : ap (𝟙 X) x = x := by
  rw [ap, (embedding C).map_id]
  rfl

lemma ap_congr {f g : X ⟶ Y} (h : f = g) (x : El X) : ap f x = ap g x :=
  h ▸ rfl

@[simp] lemma ap_zero (x : El X) : ap (0 : X ⟶ Y) x = 0 := by
  rw [ap, Functor.map_zero]
  rfl

@[simp] lemma ap_add (f g : X ⟶ Y) (x : El X) :
    ap (f + g) x = ap f x + ap g x := by
  rw [ap, Functor.map_add]
  rfl

@[simp] lemma ap_neg (f : X ⟶ Y) (x : El X) : ap (-f) x = -ap f x := by
  rw [ap, Functor.map_neg]
  rfl

@[simp] lemma ap_sub (f g : X ⟶ Y) (x : El X) :
    ap (f - g) x = ap f x - ap g x := by
  simp only [sub_eq_add_neg, ap_add, ap_neg]

@[simp] lemma ap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : El X) :
    ap (∑ i ∈ s, f i) x = ∑ i ∈ s, ap (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hn ih => simp only [Finset.sum_insert hn, ap_add, ih]

lemma mono_iff_injective (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (ap f) :=
  ((embedding C).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)

lemma epi_iff_surjective (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (ap f) :=
  ((embedding C).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)

lemma injective_ap (f : X ⟶ Y) [Mono f] : Function.Injective (ap f) :=
  (mono_iff_injective f).mp inferInstance

lemma surjective_ap (f : X ⟶ Y) [Epi f] : Function.Surjective (ap f) :=
  (epi_iff_surjective f).mp inferInstance

lemma isIso_iff_bijective (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (ap f) := by
  rw [isIso_iff_mono_and_epi, mono_iff_injective, epi_iff_surjective]
  rfl

lemma isZero_iff (X : C) : IsZero X ↔ ∀ x : El X, x = 0 := by
  rw [IsZero.iff_id_eq_zero, ap_ext_iff]
  simp

@[simp] lemma ap_hom_inv (e : X ≅ Y) (x : El X) :
    ap e.inv (ap e.hom x) = x := by
  rw [← ap_comp, e.hom_inv_id, ap_id]

@[simp] lemma ap_inv_hom (e : X ≅ Y) (y : El Y) :
    ap e.hom (ap e.inv y) = y := by
  rw [← ap_comp, e.inv_hom_id, ap_id]

@[simp] lemma ap_self_inv (f : X ⟶ Y) [IsIso f] (x : El X) :
    ap (inv f) (ap f x) = x := by
  rw [← ap_comp, IsIso.hom_inv_id, ap_id]

@[simp] lemma ap_inv_self (f : X ⟶ Y) [IsIso f] (y : El Y) :
    ap f (ap (inv f) y) = y := by
  rw [← ap_comp, IsIso.inv_hom_id, ap_id]

/-- The linear isomorphism of an isomorphism. -/
def elEquiv (e : X ≅ Y) : El X ≃ₗ[R C] El Y where
  __ := ap e.hom
  invFun := ap e.inv
  left_inv := ap_hom_inv e
  right_inv := ap_inv_hom e

@[simp] lemma elEquiv_apply (e : X ≅ Y) (x : El X) :
    elEquiv e x = ap e.hom x := rfl

@[simp] lemma elEquiv_symm_apply (e : X ≅ Y) (y : El Y) :
    (elEquiv e).symm y = ap e.inv y := rfl

/-- Build an isomorphism by giving a linear isomorphism of elements. -/
def isoOfEl (e : El X ≃ₗ[R C] El Y) : X ≅ Y where
  hom := ofEl e.toLinearMap
  inv := ofEl e.symm.toLinearMap
  hom_inv_id := by apply ap_ext; simp
  inv_hom_id := by apply ap_ext; simp

@[simp] lemma ap_isoOfEl_hom (e : El X ≃ₗ[R C] El Y) (x : El X) :
    ap (isoOfEl e).hom x = e x := by simp [isoOfEl]

@[simp] lemma ap_isoOfEl_inv (e : El X ≃ₗ[R C] El Y) (y : El Y) :
    ap (isoOfEl e).inv y = e.symm y := by simp [isoOfEl]

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
