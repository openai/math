module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs


@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]
variable (L : Len C M)
variable {X Y Z : C}

theorem len_of_isZero (h : IsZero X) : L X = 0 := L.zero' h

@[simp] theorem len_zero : L 0 = 0 := L.len_of_isZero (isZero_zero C)

theorem len_nonneg (X : C) : 0 ≤ L X := L.nonneg' X

theorem len_iso (e : X ≅ Y) : L X = L Y := L.iso' e

theorem len_of_isIso (f : X ⟶ Y) [IsIso f] : L X = L Y :=
  L.len_iso (asIso f)

theorem len_shortExact {S : ShortComplex C} (h : S.ShortExact) :
    L S.X₂ = L S.X₁ + L S.X₃ := L.exact' h

@[simp] theorem len_biprod (X Y : C) : L (X ⊞ Y) = L X + L Y := by
  let S : ShortComplex C := .mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  let s : S.Splitting := ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact L.len_shortExact s.shortExact

theorem len_subobject (S : Subobject X) : L (S : C) = L.size S := rfl

theorem size_nonneg (S : Subobject X) : 0 ≤ L.size S := L.len_nonneg _

@[simp] theorem size_mk (f : X ⟶ Y) [Mono f] :
    L.size (Subobject.mk f) = L X :=
  L.len_iso (Subobject.underlyingIso f)

@[simp] theorem size_top (X : C) : L.size (⊤ : Subobject X) = L X :=
  L.size_mk (𝟙 X)

@[simp] theorem size_bot (X : C) : L.size (⊥ : Subobject X) = 0 := by
  rw [Subobject.bot_eq_zero, L.size_mk, L.len_zero]

theorem size_kernelSubobject (f : X ⟶ Y) :
    L.size (kernelSubobject f) = L (kernel f) :=
  L.size_mk (kernel.ι f)

theorem size_imageSubobject (f : X ⟶ Y) :
    L.size (imageSubobject f) = L.rk f := rfl

theorem rk_eq_len_image (f : X ⟶ Y) : L.rk f = L (image f) :=
  L.size_mk (image.ι f)

theorem rk_nonneg (f : X ⟶ Y) : 0 ≤ L.rk f := L.size_nonneg _

@[simp] theorem rk_zero : L.rk (0 : X ⟶ Y) = 0 := by
  rw [← L.size_imageSubobject, imageSubobject_zero, L.size_bot]

theorem rk_of_mono (f : X ⟶ Y) [Mono f] : L.rk f = L X :=
  (L.rk_eq_len_image f).trans (L.len_iso (imageMonoIsoSource f))

theorem rk_of_epi (f : X ⟶ Y) [Epi f] : L.rk f = L Y := by
  have := epi_of_epi_fac (image.fac f)
  have := isIso_of_mono_of_epi (image.ι f)
  exact (L.rk_eq_len_image f).trans (L.len_of_isIso (image.ι f))

@[simp] theorem rk_id (X : C) : L.rk (𝟙 X) = L X := L.rk_of_mono _

@[simp] theorem rk_arrow (S : Subobject X) : L.rk S.arrow = L.size S := L.rk_of_mono _

theorem size_kernel_add_rk (f : X ⟶ Y) :
    L.size (kernelSubobject f) + L.rk f = L X := by
  let g := factorThruImage f
  have h : kernelSubobject f = kernelSubobject g := by
    simpa only [g, image.fac] using kernelSubobject_comp_mono g (image.ι f)
  rw [h, L.size_kernelSubobject, L.rk_eq_len_image]
  exact (L.len_shortExact (.mk' (ShortComplex.exact_kernel g)
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g)))).symm

theorem len_kernel_add_rk (f : X ⟶ Y) :
    L (kernel f) + L.rk f = L X := by
  rw [← L.size_kernelSubobject, L.size_kernel_add_rk]

theorem rk_add_rk {S : ShortComplex C} (h : S.Exact) :
    L.rk S.f + L.rk S.g = L S.X₂ := by
  rw [← L.size_imageSubobject, S.exact_iff_image_eq_kernel.mp h, L.size_kernel_add_rk]

theorem rk_add_len_cokernel (f : X ⟶ Y) :
    L.rk f + L (cokernel f) = L Y := by
  rw [← L.rk_of_epi (cokernel.π f)]
  exact L.rk_add_rk (ShortComplex.exact_cokernel f)

theorem len_add_len_cokernel (f : X ⟶ Y) [Mono f] :
    L X + L (cokernel f) = L Y := by
  rw [← L.rk_of_mono f, L.rk_add_len_cokernel]

theorem len_kernel_add_len (f : X ⟶ Y) [Epi f] :
    L (kernel f) + L Y = L X := by
  rw [← L.rk_of_epi f, L.len_kernel_add_rk]

theorem size_add_len_quot (S : Subobject X) :
    L.size S + L S.quot = L X := L.len_add_len_cokernel S.arrow

section Ordered
variable [IsOrderedAddMonoid M]

theorem len_le_of_mono (f : X ⟶ Y) [Mono f] : L X ≤ L Y :=
  (le_add_of_nonneg_right (L.len_nonneg _)).trans_eq (L.len_add_len_cokernel f)

theorem len_le_of_epi (f : X ⟶ Y) [Epi f] : L Y ≤ L X :=
  (le_add_of_nonneg_left (L.len_nonneg _)).trans_eq (L.len_kernel_add_len f)

theorem size_le_len (S : Subobject X) : L.size S ≤ L X := L.len_le_of_mono S.arrow

theorem len_quot_le (S : Subobject X) : L S.quot ≤ L X := L.len_le_of_epi S.proj

theorem len_kernel_le (f : X ⟶ Y) : L (kernel f) ≤ L X := L.len_le_of_mono (kernel.ι f)

theorem len_cokernel_le (f : X ⟶ Y) : L (cokernel f) ≤ L Y := L.len_le_of_epi (cokernel.π f)

theorem size_mono : Monotone (L.size : Subobject X → M) :=
  fun S T h => L.len_le_of_mono (S.ofLE T h)

theorem rk_le_len_source (f : X ⟶ Y) : L.rk f ≤ L X :=
  (le_add_of_nonneg_left (L.len_nonneg _)).trans_eq (L.len_kernel_add_rk f)

theorem rk_le_len_target (f : X ⟶ Y) : L.rk f ≤ L Y := L.size_le_len _

theorem len_le_of_exact {S : ShortComplex C} (h : S.Exact) :
    L S.X₂ ≤ L S.X₁ + L S.X₃ := by
  rw [← L.rk_add_rk h]
  exact add_le_add (L.rk_le_len_source _) (L.rk_le_len_target _)

end Ordered

section Faithful
variable (hL : L.Faithful)
include hL

theorem len_eq_zero : L X = 0 ↔ IsZero X := ⟨fun h => hL h, L.len_of_isZero⟩

theorem size_eq_zero (S : Subobject X) : L.size S = 0 ↔ S = ⊥ := by
  refine ⟨fun h => ?_, fun h => h ▸ L.size_bot _⟩
  have h' : IsZero (S : C) := hL h
  exact (Subobject.mk_arrow S).symm.trans (Subobject.mk_eq_bot_iff_zero.mpr (h'.eq_of_src _ _))

theorem rk_eq_zero (f : X ⟶ Y) : L.rk f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ L.rk_zero⟩
  rw [L.rk_eq_len_image, L.len_eq_zero hL] at h
  exact (image.fac f).symm.trans (by rw [h.eq_of_src (image.ι f) 0, comp_zero])

variable [IsOrderedAddMonoid M]

theorem mono_of_len_le_rk {f : X ⟶ Y} (h : L X ≤ L.rk f) (hX : AddLECancellable (L X)) :
    Mono f := by
  have hk : L (kernel f) ≤ 0 := by
    apply hX.add_le_add_iff_right.mp
    rw [zero_add]
    exact (add_le_add le_rfl h).trans_eq (L.len_kernel_add_rk _)
  exact Abelian.mono_of_kernel_ι_eq_zero f
    ((hL (hk.antisymm (L.len_nonneg _))).eq_of_src _ _)

theorem epi_of_len_le_rk {f : X ⟶ Y} (h : L Y ≤ L.rk f) (hY : AddLECancellable (L Y)) :
    Epi f := by
  have hk : L (cokernel f) ≤ 0 := by
    apply hY.add_le_add_iff_left.mp
    rw [add_zero]
    exact (add_le_add h le_rfl).trans_eq (L.rk_add_len_cokernel _)
  exact Abelian.epi_of_cokernel_π_eq_zero f
    ((hL (hk.antisymm (L.len_nonneg _))).eq_of_tgt _ _)

theorem rk_eq_len_source_iff (f : X ⟶ Y) (hX : AddLECancellable (L X)) :
    L.rk f = L X ↔ Mono f :=
  ⟨fun h => L.mono_of_len_le_rk hL h.ge hX, fun _ => L.rk_of_mono f⟩

theorem rk_eq_len_target_iff (f : X ⟶ Y) (hY : AddLECancellable (L Y)) :
    L.rk f = L Y ↔ Epi f :=
  ⟨fun h => L.epi_of_len_le_rk hL h.ge hY, fun _ => L.rk_of_epi f⟩

theorem isIso_of_mono_of_len_le (f : X ⟶ Y) [Mono f] (h : L Y ≤ L X)
    (hX : AddLECancellable (L X)) : IsIso f := by
  have : Epi f := L.epi_of_len_le_rk hL (by rw [L.rk_of_mono]; exact h)
    (by rwa [h.antisymm (L.len_le_of_mono f)])
  exact isIso_of_mono_of_epi _

theorem isIso_of_epi_of_len_le (f : X ⟶ Y) [Epi f] (h : L X ≤ L Y)
    (hY : AddLECancellable (L Y)) : IsIso f := by
  have : Mono f := L.mono_of_len_le_rk hL (by rw [L.rk_of_epi]; exact h)
    (by rwa [h.antisymm (L.len_le_of_epi f)])
  exact isIso_of_mono_of_epi _

theorem eq_of_le_of_size_le {S T : Subobject X} (h : S ≤ T) (hst : L.size T ≤ L.size S)
    (hS : AddLECancellable (L.size S)) : S = T := by
  have := L.isIso_of_mono_of_len_le hL (S.ofLE T h) hst hS
  exact Subobject.eq_of_comm (asIso (S.ofLE T h)) (Subobject.ofLE_arrow h)

theorem size_eq_len_iff (S : Subobject X) (hX : AddLECancellable (L X)) :
    L.size S = L X ↔ S = ⊤ := by
  refine ⟨fun h => ?_, fun h => h ▸ L.size_top _⟩
  exact L.eq_of_le_of_size_le hL le_top (by rw [h, L.size_top]) (by rwa [h])

end Faithful

-- In abelian categories we use finite biproducts unconditionally.
instance (priority := 50) : HasFiniteBiproducts C :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem len_biproduct {J : Type*} [Fintype J] (A : J → C) :
    L (⨁ A) = ∑ j, L (A j) := by
  classical
  induction n : Fintype.card J using Nat.strong_induction_on generalizing J with
  | h _ ih =>
    cases isEmpty_or_nonempty J with
    | inl h =>
        rw [Fintype.sum_empty]
        exact L.len_of_isZero ((IsZero.iff_id_eq_zero _).mpr
          (biproduct.hom_ext _ _ (fun j => isEmptyElim j)))
    | inr h =>
        obtain ⟨i⟩ := h
        rw [← L.len_add_len_cokernel (biproduct.ι A i),
            L.len_iso (cokernelBiproductιIso A i),
            ih (Fintype.card {j // j ≠ i})
              ((Fintype.card_subtype_lt (x := i) (by simp)).trans_eq n) _ rfl]
        have e := Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => L (A j))
        rw [@Fintype.sum_unique M _ (Subtype.fintype (· = i)) _ _] at e
        exact e

theorem len_bicone {J : Type*} [Fintype J] {A : J → C} {b : Bicone A}
    (h : b.IsBilimit) : L b.pt = ∑ j, L (A j) := by
  rw [L.len_iso (biproduct.uniqueUpToIso _ h), L.len_biproduct]

section Constructions

@[ext] theorem ext {L L' : Len C M} (h : ∀ X, L X = L' X) : L = L' := by
  cases L; cases L'
  dsimp at h
  cases funext h
  rfl

variable {D : Type*} [Category* D] [Abelian D]
variable (F : D ⥤ C) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- Restrict along an exact functor. -/
def precomp : Len D M where
  toFun X := L (F.obj X)
  zero' h := L.len_of_isZero (F.map_isZero h)
  nonneg' _ := L.len_nonneg _
  iso' e := L.len_iso (F.mapIso e)
  exact' h := L.len_shortExact (h.map_of_exact F)

@[simp] theorem precomp_apply (X) : L.precomp F X = L (F.obj X) := rfl

theorem faithful_precomp [F.Faithful] (hL : L.Faithful) : (L.precomp F).Faithful := by
  intro X h
  have hz : IsZero (F.obj X) := hL h
  exact (IsZero.iff_id_eq_zero _).mpr (F.map_injective (hz.eq_of_src _ _))

variable {N : Type*} [AddCommMonoid N] [PartialOrder N]
variable (f : M → N) (h0 : f 0 = 0) (hn : ∀ X, 0 ≤ f (L X))
  (ha : ∀ X Y, f (L X + L Y) = f (L X) + f (L Y))

/-- Postcompose with a function additive on the range. -/
def map (f : M → N) (h0 : f 0 = 0) (hn : ∀ X, 0 ≤ f (L X))
    (ha : ∀ X Y, f (L X + L Y) = f (L X) + f (L Y)) : Len C N where
  toFun X := f (L X)
  zero' h := by rw [L.len_of_isZero h, h0]
  nonneg' := hn
  iso' e := congrArg f (L.len_iso e)
  exact' h := by rw [L.len_shortExact h, ha]

@[simp] theorem map_apply (X) : L.map f h0 hn ha X = f (L X) := rfl

theorem faithful_map (hL : L.Faithful) (hf : ∀ X, f (L X) = 0 → L X = 0) :
    (L.map f h0 hn ha).Faithful :=
  fun X h => hL (hf X h)

end Constructions

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len
