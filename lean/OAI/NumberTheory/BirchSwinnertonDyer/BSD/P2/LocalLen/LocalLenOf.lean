module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthFinite

/-!
# Common examples of `LocalLen`

* `total`: length function on whole category.
* `finite`: real part of an extended-valued length, working on
  the subcategory of objects of finite length.
* `essential`: length on the essential image under a fully faithful
  exact functor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped ENNReal

namespace BSD.P2.LocalLen

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

section

variable (L : Len C ℝ)

/-- Length on whole category. -/
def total : LocalLen C where
  ok := ⊤
  iso_closed := by infer_instance
  kernel_closed := by infer_instance
  cokernel_closed := by infer_instance
  product_closed := by infer_instance
  len := L
  iso := L.len_iso
  zero := L.len_of_isZero
  nonneg _ := L.len_nonneg _
  exact he _ _ _ := L.len_shortExact he

@[simp] lemma total_ok (X) : (total L).ok X := trivial

@[simp] lemma total_len (X) : (total L).len X = L X := rfl

lemma faithful_total (h : L.Faithful) : (total L).Faithful := fun _ _ hz => h hz

end

section

variable (L : Len C ℝ≥0∞)

/-- Finite-length subcategory. -/
def finite : LocalLen C where
  ok := L.finite
  iso_closed := by infer_instance
  kernel_closed := by infer_instance
  cokernel_closed := by infer_instance
  product_closed := by infer_instance
  len X := (L X).toReal
  iso e := by rw [L.len_iso e]
  zero h := by rw [L.len_of_isZero h, ENNReal.toReal_zero]
  nonneg _ := ENNReal.toReal_nonneg
  exact he h₁ _ h₃ := by rw [L.len_shortExact he, ENNReal.toReal_add h₁ h₃]

@[simp] lemma finite_ok (X) : (finite L).ok X ↔ L X ≠ ∞ := Iff.rfl

@[simp] lemma finite_len (X) : (finite L).len X = (L X).toReal := rfl

lemma faithful_finite (h : L.Faithful) : (finite L).Faithful :=
  fun _ hX hz => h ((ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hX)

end

section

variable (F : C ⥤ D) [F.Full] [F.Faithful]

lemma essential_kernel_closed [PreservesFiniteLimits F] :
    F.essImage.IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f,k,hk,h⟩
  exact F.essImage.prop_of_isLimit hk (by rintro (_|_); exact h.1; exact h.2)

lemma essential_cokernel_closed [PreservesFiniteColimits F] :
    F.essImage.IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f,k,hk,h⟩
  exact F.essImage.prop_of_isColimit hk (by rintro (_|_); exact h.1; exact h.2)

omit [Abelian D] in
lemma essential_product_closed [PreservesFiniteLimits F] :
    F.essImage.IsClosedUnderFiniteProducts := by
  constructor
  intro J _
  let := Fintype.ofFinite J
  infer_instance

variable (L : Len C ℝ)

open scoped Classical in
/-- Size function for the essential-image length. -/
def imageLength (X : D) : ℝ :=
  if h : F.essImage X then L h.choose else 0

omit [Abelian D] in
lemma imageLength_eq {A X} (e : F.obj A ≅ X) : imageLength F L X = L A := by
  have h : F.essImage X := ⟨A,⟨e⟩⟩
  rw [imageLength,_root_.dite_eq_left h]
  exact L.len_iso (F.preimageIso (h.choose_spec.some ≪≫ e.symm))

omit [Abelian D] in
lemma imageLength_iso {X Y} (e : X ≅ Y) : imageLength F L X = imageLength F L Y := by
  by_cases h : F.essImage X
  · obtain ⟨A,⟨i⟩⟩ := h
    rw [imageLength_eq _ _ i, imageLength_eq _ _ (i ≪≫ e)]
  · have h' : ¬ F.essImage Y := fun hy => h (F.essImage.prop_of_iso e.symm hy)
    simp [imageLength,h,h']

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma imageLength_exact {S : ShortComplex D} (h : S.ShortExact)
    (h₁ : F.essImage S.X₁) (h₂ : F.essImage S.X₂) :
    imageLength F L S.X₂ = imageLength F L S.X₁ + imageLength F L S.X₃ := by
  obtain ⟨X,⟨e⟩⟩ := h₁
  obtain ⟨Y,⟨e'⟩⟩ := h₂
  let f := F.preimage (e.hom ≫ S.f ≫ e'.inv)
  have := h.mono_f
  have hm : Mono f := F.mono_of_mono_map (by
    dsimp [f]
    rw [F.map_preimage]
    infer_instance)
  let e'' : F.obj (cokernel f) ≅ S.X₃ :=
    PreservesCokernel.iso F f ≪≫
      cokernel.mapIso _ S.f e e' (by simp [f]) ≪≫
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) h.gIsCokernel
  rw [imageLength_eq _ _ e', imageLength_eq _ _ e, imageLength_eq _ _ e'',
    L.len_add_len_cokernel f]

open scoped ZeroObject

/-- Length on the essential image under a fully faithful exact functor. -/
def essential : LocalLen D where
  ok := F.essImage
  iso_closed := by infer_instance
  kernel_closed := essential_kernel_closed F
  cokernel_closed := essential_cokernel_closed F
  product_closed := essential_product_closed F
  len := imageLength F L
  iso := imageLength_iso F L
  zero h := (imageLength_eq F L ((F.map_isZero (isZero_zero C)).iso h)).trans L.len_zero
  nonneg h := by
    obtain ⟨X,⟨e⟩⟩ := h
    rw [imageLength_eq _ _ e]
    exact L.len_nonneg _
  exact he h₁ h₂ _ := imageLength_exact F L he h₁ h₂

@[simp] lemma essential_ok : (essential F L).ok = F.essImage := rfl

lemma essential_len_eq {A X} (e : F.obj A ≅ X) : (essential F L).len X = L A :=
  imageLength_eq F L e

@[simp] lemma essential_len_obj (A) : (essential F L).len (F.obj A) = L A :=
  essential_len_eq F L (Iso.refl _)

lemma faithful_essential (h : L.Faithful) : (essential F L).Faithful := by
  rintro X ⟨A,⟨e⟩⟩ hz
  rw [essential_len_eq _ _ e] at hz
  exact (F.map_isZero (h hz)).of_iso e.symm

end

end BSD.P2.LocalLen

end OAI.NumberTheory.BirchSwinnertonDyer
