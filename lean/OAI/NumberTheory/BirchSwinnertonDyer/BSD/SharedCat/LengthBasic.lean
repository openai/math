module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete

/-!
# Standard length: core API

Mostly wrappers around the general results in `Len`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z : C}

theorem len_of_isZero (h : IsZero X) : len X = 0 :=
  (Length.std C).len_of_isZero h

@[simp] theorem len_zero : len (0 : C) = 0 :=
  (Length.std C).len_zero

theorem len_nonneg (X : C) : 0 ≤ len X :=
  (Length.std C).len_nonneg X

theorem len_iso (e : X ≅ Y) : len X = len Y :=
  (Length.std C).len_iso e

theorem len_of_isIso (f : X ⟶ Y) [IsIso f] : len X = len Y :=
  (Length.std C).len_of_isIso f

theorem len_shortExact {S : ShortComplex C} (h : S.ShortExact) :
    len S.X₂ = len S.X₁ + len S.X₃ :=
  (Length.std C).len_shortExact h

@[simp] theorem len_biprod (X Y : C) : len (X ⊞ Y) = len X + len Y :=
  (Length.std C).len_biprod X Y

theorem len_subobject (S : Subobject X) : len (S : C) = size S :=
  (Length.std C).len_subobject S

@[simp] theorem size_mk (f : X ⟶ Y) [Mono f] :
    size (Subobject.mk f) = len X :=
  (Length.std C).size_mk f

@[simp] theorem size_top (X : C) : size (⊤ : Subobject X) = len X :=
  (Length.std C).size_top X

theorem size_kernelSubobject (f : X ⟶ Y) :
    size (kernelSubobject f) = len (kernel f) :=
  (Length.std C).size_kernelSubobject f

theorem size_imageSubobject (f : X ⟶ Y) :
    size (imageSubobject f) = rk f :=
  (Length.std C).size_imageSubobject f

theorem rk_eq_len_image (f : X ⟶ Y) : rk f = len (image f) :=
  (Length.std C).rk_eq_len_image f

theorem rk_nonneg (f : X ⟶ Y) : 0 ≤ rk f :=
  (Length.std C).rk_nonneg f

@[simp] theorem rk_zero : rk (0 : X ⟶ Y) = 0 :=
  (Length.std C).rk_zero

theorem rk_of_mono (f : X ⟶ Y) [Mono f] : rk f = len X :=
  (Length.std C).rk_of_mono f

theorem rk_of_epi (f : X ⟶ Y) [Epi f] : rk f = len Y :=
  (Length.std C).rk_of_epi f

@[simp] theorem rk_id (X : C) : rk (𝟙 X) = len X :=
  (Length.std C).rk_id X

@[simp] theorem rk_arrow (S : Subobject X) : rk S.arrow = size S :=
  (Length.std C).rk_arrow S

theorem size_kernel_add_rk (f : X ⟶ Y) :
    size (kernelSubobject f) + rk f = len X :=
  (Length.std C).size_kernel_add_rk f

theorem len_kernel_add_rk (f : X ⟶ Y) :
    len (kernel f) + rk f = len X :=
  (Length.std C).len_kernel_add_rk f

theorem rk_add_rk {S : ShortComplex C} (h : S.Exact) :
    rk S.f + rk S.g = len S.X₂ :=
  (Length.std C).rk_add_rk h

theorem rk_add_len_cokernel (f : X ⟶ Y) :
    rk f + len (cokernel f) = len Y :=
  (Length.std C).rk_add_len_cokernel f

theorem len_add_len_cokernel (f : X ⟶ Y) [Mono f] :
    len X + len (cokernel f) = len Y :=
  (Length.std C).len_add_len_cokernel f

theorem len_kernel_add_len (f : X ⟶ Y) [Epi f] :
    len (kernel f) + len Y = len X :=
  (Length.std C).len_kernel_add_len f

theorem size_add_len_quot (S : Subobject X) :
    size S + len S.quot = len X :=
  (Length.std C).size_add_len_quot S

theorem len_le_of_mono (f : X ⟶ Y) [Mono f] : len X ≤ len Y :=
  (Length.std C).len_le_of_mono f

theorem len_le_of_epi (f : X ⟶ Y) [Epi f] : len Y ≤ len X :=
  (Length.std C).len_le_of_epi f

theorem size_le_len (S : Subobject X) : size S ≤ len X :=
  (Length.std C).size_le_len S

theorem len_quot_le (S : Subobject X) : len S.quot ≤ len X :=
  (Length.std C).len_quot_le S

theorem len_kernel_le (f : X ⟶ Y) : len (kernel f) ≤ len X :=
  (Length.std C).len_kernel_le f

theorem len_cokernel_le (f : X ⟶ Y) : len (cokernel f) ≤ len Y :=
  (Length.std C).len_cokernel_le f

theorem rk_le_len_source (f : X ⟶ Y) : rk f ≤ len X :=
  (Length.std C).rk_le_len_source f

theorem rk_le_len_target (f : X ⟶ Y) : rk f ≤ len Y :=
  (Length.std C).rk_le_len_target f

theorem len_le_of_exact {S : ShortComplex C} (h : S.Exact) :
    len S.X₂ ≤ len S.X₁ + len S.X₃ :=
  (Length.std C).len_le_of_exact h

@[simp] theorem len_eq_zero : len X = 0 ↔ IsZero X :=
  (Length.std C).len_eq_zero Length.faithful

@[simp] theorem rk_eq_zero (f : X ⟶ Y) : rk f = 0 ↔ f = 0 :=
  (Length.std C).rk_eq_zero Length.faithful f

theorem mono_of_len_le_rk {f : X ⟶ Y} (h : len X ≤ rk f) :
    Mono f :=
  (Length.std C).mono_of_len_le_rk Length.faithful h Contravariant.AddLECancellable

theorem epi_of_len_le_rk {f : X ⟶ Y} (h : len Y ≤ rk f) :
    Epi f :=
  (Length.std C).epi_of_len_le_rk Length.faithful h Contravariant.AddLECancellable

theorem rk_eq_len_source_iff (f : X ⟶ Y) :
    rk f = len X ↔ Mono f :=
  (Length.std C).rk_eq_len_source_iff Length.faithful f Contravariant.AddLECancellable

theorem rk_eq_len_target_iff (f : X ⟶ Y) :
    rk f = len Y ↔ Epi f :=
  (Length.std C).rk_eq_len_target_iff Length.faithful f Contravariant.AddLECancellable

theorem isIso_of_mono_of_len_le (f : X ⟶ Y) [Mono f] (h : len Y ≤ len X) : IsIso f :=
  (Length.std C).isIso_of_mono_of_len_le Length.faithful f h Contravariant.AddLECancellable

theorem isIso_of_epi_of_len_le (f : X ⟶ Y) [Epi f] (h : len X ≤ len Y) : IsIso f :=
  (Length.std C).isIso_of_epi_of_len_le Length.faithful f h Contravariant.AddLECancellable

theorem size_eq_len_iff (S : Subobject X) :
    size S = len X ↔ S = ⊤ :=
  (Length.std C).size_eq_len_iff Length.faithful S Contravariant.AddLECancellable

theorem len_biproduct {J : Type*} [Fintype J] (A : J → C) :
    len (⨁ A) = ∑ j, len (A j) :=
  (Length.std C).len_biproduct A

theorem len_bicone {J : Type*} [Fintype J] {A : J → C} {b : Bicone A}
    (h : b.IsBilimit) : len b.pt = ∑ j, len (A j) :=
  (Length.std C).len_bicone h

theorem rk_add_rk_le {f : X ⟶ Y} {g : Y ⟶ Z} (h : f ≫ g = 0) :
    rk f + rk g ≤ len Y := by
  rw [← size_kernel_add_rk g]
  exact add_le_add (show size (imageSubobject f) ≤ _ from size_mono (image_le_kernel f g h)) le_rfl

theorem exact_of_len_le_rk_add_rk {S : ShortComplex C} (h : len S.X₂ ≤ rk S.f + rk S.g) :
    S.Exact := by
  rw [S.exact_iff_image_eq_kernel]
  refine eq_of_le_of_size_le (image_le_kernel _ _ S.zero) ?_
  rw [← size_kernel_add_rk S.g, ← size_imageSubobject S.f] at h
  simpa only [add_le_add_iff_right] using h

theorem exact_iff_rk_add_rk {S : ShortComplex C} : S.Exact ↔ rk S.f + rk S.g = len S.X₂ :=
  ⟨rk_add_rk, fun h => exact_of_len_le_rk_add_rk h.ge⟩

theorem len_pos : 0 < len X ↔ ¬ IsZero X := by
  rw [lt_iff_le_and_ne, and_iff_right (len_nonneg X), ne_comm, Ne, len_eq_zero]

theorem rk_pos (f : X ⟶ Y) : 0 < rk f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (rk_nonneg f), ne_comm, Ne, rk_eq_zero]

theorem len_kernel (f : X ⟶ Y) : len (kernel f) = len X - rk f :=
  eq_sub_of_add_eq (len_kernel_add_rk f)

theorem len_cokernel (f : X ⟶ Y) : len (cokernel f) = len Y - rk f :=
  eq_sub_of_add_eq' (rk_add_len_cokernel f)

theorem len_quot (S : Subobject X) : len S.quot = len X - size S :=
  eq_sub_of_add_eq' (size_add_len_quot S)

theorem dist_le_len (S T : Subobject X) : dist S T ≤ len X :=
  (dist_le_size_top S T).trans_eq (size_top _)

export Length.Multiplicative (len_tensor len_unit)

/-- Prove completeness from metric completeness alone. -/
theorem Length.Complete.of_completeSpace (h : ∀ X : C, CompleteSpace (Subobject X)) :
    Length.Complete C where
  completeSpace := h
  lubs _ := LengthLattice.exists_isLUB

omit [Length C] in
@[ext] theorem Length.ext {L K : Length C} (h : ∀ X, L.chosen X = K.chosen X) : L = K := by
  cases L; cases K
  dsimp at h
  cases Len.ext h
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
