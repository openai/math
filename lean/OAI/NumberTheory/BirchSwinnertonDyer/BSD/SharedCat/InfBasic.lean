module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs

/-!
# Standard extended length: core API

Mostly wrappers around the general results in `Len`.
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ZeroObject ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
variable {X Y Z : C}

theorem elen_of_isZero (h : IsZero X) : elen X = 0 :=
  (LengthInf.std C).len_of_isZero h

@[simp] theorem elen_zero : elen (0 : C) = 0 :=
  (LengthInf.std C).len_zero

theorem elen_nonneg (X : C) : 0 ≤ elen X :=
  (LengthInf.std C).len_nonneg X

theorem elen_iso (e : X ≅ Y) : elen X = elen Y :=
  (LengthInf.std C).len_iso e

theorem elen_of_isIso (f : X ⟶ Y) [IsIso f] : elen X = elen Y :=
  (LengthInf.std C).len_of_isIso f

theorem elen_shortExact {S : ShortComplex C} (h : S.ShortExact) :
    elen S.X₂ = elen S.X₁ + elen S.X₃ :=
  (LengthInf.std C).len_shortExact h

@[simp] theorem elen_biprod (X Y : C) : elen (X ⊞ Y) = elen X + elen Y :=
  (LengthInf.std C).len_biprod X Y

theorem elen_subobject (S : Subobject X) : elen (S : C) = esize S :=
  (LengthInf.std C).len_subobject S

theorem esize_nonneg (S : Subobject X) : 0 ≤ esize S :=
  (LengthInf.std C).size_nonneg S

@[simp] theorem esize_mk (f : X ⟶ Y) [Mono f] :
    esize (Subobject.mk f) = elen X :=
  (LengthInf.std C).size_mk f

@[simp] theorem esize_top (X : C) : esize (⊤ : Subobject X) = elen X :=
  (LengthInf.std C).size_top X

@[simp] theorem esize_bot (X : C) : esize (⊥ : Subobject X) = 0 :=
  (LengthInf.std C).size_bot X

theorem esize_kernelSubobject (f : X ⟶ Y) :
    esize (kernelSubobject f) = elen (kernel f) :=
  (LengthInf.std C).size_kernelSubobject f

theorem esize_imageSubobject (f : X ⟶ Y) :
    esize (imageSubobject f) = erk f :=
  (LengthInf.std C).size_imageSubobject f

theorem erk_eq_elen_image (f : X ⟶ Y) : erk f = elen (image f) :=
  (LengthInf.std C).rk_eq_len_image f

theorem erk_nonneg (f : X ⟶ Y) : 0 ≤ erk f :=
  (LengthInf.std C).rk_nonneg f

@[simp] theorem erk_zero : erk (0 : X ⟶ Y) = 0 :=
  (LengthInf.std C).rk_zero

theorem erk_of_mono (f : X ⟶ Y) [Mono f] : erk f = elen X :=
  (LengthInf.std C).rk_of_mono f

theorem erk_of_epi (f : X ⟶ Y) [Epi f] : erk f = elen Y :=
  (LengthInf.std C).rk_of_epi f

@[simp] theorem erk_id (X : C) : erk (𝟙 X) = elen X :=
  (LengthInf.std C).rk_id X

@[simp] theorem erk_arrow (S : Subobject X) : erk S.arrow = esize S :=
  (LengthInf.std C).rk_arrow S

theorem esize_kernel_add_erk (f : X ⟶ Y) :
    esize (kernelSubobject f) + erk f = elen X :=
  (LengthInf.std C).size_kernel_add_rk f

theorem elen_kernel_add_erk (f : X ⟶ Y) :
    elen (kernel f) + erk f = elen X :=
  (LengthInf.std C).len_kernel_add_rk f

theorem erk_add_erk {S : ShortComplex C} (h : S.Exact) :
    erk S.f + erk S.g = elen S.X₂ :=
  (LengthInf.std C).rk_add_rk h

theorem erk_add_elen_cokernel (f : X ⟶ Y) :
    erk f + elen (cokernel f) = elen Y :=
  (LengthInf.std C).rk_add_len_cokernel f

theorem elen_add_elen_cokernel (f : X ⟶ Y) [Mono f] :
    elen X + elen (cokernel f) = elen Y :=
  (LengthInf.std C).len_add_len_cokernel f

theorem elen_kernel_add_elen (f : X ⟶ Y) [Epi f] :
    elen (kernel f) + elen Y = elen X :=
  (LengthInf.std C).len_kernel_add_len f

theorem esize_add_elen_quot (S : Subobject X) :
    esize S + elen S.quot = elen X :=
  (LengthInf.std C).size_add_len_quot S

theorem elen_le_of_mono (f : X ⟶ Y) [Mono f] : elen X ≤ elen Y :=
  (LengthInf.std C).len_le_of_mono f

theorem elen_le_of_epi (f : X ⟶ Y) [Epi f] : elen Y ≤ elen X :=
  (LengthInf.std C).len_le_of_epi f

theorem esize_le_elen (S : Subobject X) : esize S ≤ elen X :=
  (LengthInf.std C).size_le_len S

theorem elen_quot_le (S : Subobject X) : elen S.quot ≤ elen X :=
  (LengthInf.std C).len_quot_le S

theorem elen_kernel_le (f : X ⟶ Y) : elen (kernel f) ≤ elen X :=
  (LengthInf.std C).len_kernel_le f

theorem elen_cokernel_le (f : X ⟶ Y) : elen (cokernel f) ≤ elen Y :=
  (LengthInf.std C).len_cokernel_le f

theorem esize_mono : Monotone (esize : Subobject X → ℝ≥0∞) :=
  (LengthInf.std C).size_mono

theorem erk_le_elen_source (f : X ⟶ Y) : erk f ≤ elen X :=
  (LengthInf.std C).rk_le_len_source f

theorem erk_le_elen_target (f : X ⟶ Y) : erk f ≤ elen Y :=
  (LengthInf.std C).rk_le_len_target f

theorem elen_le_of_exact {S : ShortComplex C} (h : S.Exact) :
    elen S.X₂ ≤ elen S.X₁ + elen S.X₃ :=
  (LengthInf.std C).len_le_of_exact h

@[simp] theorem elen_eq_zero : elen X = 0 ↔ IsZero X :=
  (LengthInf.std C).len_eq_zero LengthInf.faithful

@[simp] theorem esize_eq_zero (S : Subobject X) : esize S = 0 ↔ S = ⊥ :=
  (LengthInf.std C).size_eq_zero LengthInf.faithful S

@[simp] theorem erk_eq_zero (f : X ⟶ Y) : erk f = 0 ↔ f = 0 :=
  (LengthInf.std C).rk_eq_zero LengthInf.faithful f

theorem mono_of_elen_le_erk {f : X ⟶ Y} (h : elen X ≤ erk f) (hX : elen X ≠ ∞) :
    Mono f :=
  (LengthInf.std C).mono_of_len_le_rk LengthInf.faithful h (ENNReal.cancel_of_ne hX)

theorem epi_of_elen_le_erk {f : X ⟶ Y} (h : elen Y ≤ erk f) (hY : elen Y ≠ ∞) :
    Epi f :=
  (LengthInf.std C).epi_of_len_le_rk LengthInf.faithful h (ENNReal.cancel_of_ne hY)

theorem erk_eq_elen_source_iff (f : X ⟶ Y) (hX : elen X ≠ ∞) :
    erk f = elen X ↔ Mono f :=
  (LengthInf.std C).rk_eq_len_source_iff LengthInf.faithful f (ENNReal.cancel_of_ne hX)

theorem erk_eq_elen_target_iff (f : X ⟶ Y) (hY : elen Y ≠ ∞) :
    erk f = elen Y ↔ Epi f :=
  (LengthInf.std C).rk_eq_len_target_iff LengthInf.faithful f (ENNReal.cancel_of_ne hY)

theorem isIso_of_mono_of_elen_le (f : X ⟶ Y) [Mono f] (h : elen Y ≤ elen X)
    (hX : elen X ≠ ∞) : IsIso f :=
  (LengthInf.std C).isIso_of_mono_of_len_le LengthInf.faithful f h (ENNReal.cancel_of_ne hX)

theorem isIso_of_epi_of_elen_le (f : X ⟶ Y) [Epi f] (h : elen X ≤ elen Y)
    (hY : elen Y ≠ ∞) : IsIso f :=
  (LengthInf.std C).isIso_of_epi_of_len_le LengthInf.faithful f h (ENNReal.cancel_of_ne hY)

theorem eq_of_le_of_esize_le {S T : Subobject X} (h : S ≤ T) (hst : esize T ≤ esize S)
    (hS : esize S ≠ ∞) : S = T :=
  (LengthInf.std C).eq_of_le_of_size_le LengthInf.faithful h hst (ENNReal.cancel_of_ne hS)

theorem esize_eq_elen_iff (S : Subobject X) (hX : elen X ≠ ∞) :
    esize S = elen X ↔ S = ⊤ :=
  (LengthInf.std C).size_eq_len_iff LengthInf.faithful S (ENNReal.cancel_of_ne hX)

theorem elen_biproduct {J : Type*} [Fintype J] (A : J → C) :
    elen (⨁ A) = ∑ j, elen (A j) :=
  (LengthInf.std C).len_biproduct A

theorem elen_bicone {J : Type*} [Fintype J] {A : J → C} {b : Bicone A}
    (h : b.IsBilimit) : elen b.pt = ∑ j, elen (A j) :=
  (LengthInf.std C).len_bicone h

theorem elen_kernel (f : X ⟶ Y) (hf : erk f ≠ ∞) :
    elen (kernel f) = elen X - erk f :=
  (ENNReal.cancel_of_ne hf).eq_tsub_of_add_eq (elen_kernel_add_erk f)

theorem elen_cokernel (f : X ⟶ Y) (hf : erk f ≠ ∞) :
    elen (cokernel f) = elen Y - erk f :=
  (ENNReal.cancel_of_ne hf).eq_tsub_of_add_eq ((add_comm ..).trans (erk_add_elen_cokernel f))

theorem elen_quot (S : Subobject X) (hS : esize S ≠ ∞) :
    elen S.quot = elen X - esize S :=
  (ENNReal.cancel_of_ne hS).eq_tsub_of_add_eq ((add_comm ..).trans (esize_add_elen_quot S))

theorem esize_ne_top (S : Subobject X) (hX : elen X ≠ ∞) : esize S ≠ ∞ :=
  ne_top_of_le_ne_top hX (esize_le_elen S)

theorem esize_strictMono (hX : elen X ≠ ∞) : StrictMono (esize : Subobject X → ℝ≥0∞) :=
  fun _ _ h => lt_of_not_ge fun h' => h.ne (eq_of_le_of_esize_le h.le h' (esize_ne_top _ hX))


omit [LengthInf C] in
@[ext] theorem LengthInf.ext {L K : LengthInf C} (h : ∀ X, L.chosen X = K.chosen X) : L = K := by
  cases L; cases K
  dsimp at h
  cases Len.ext h
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
