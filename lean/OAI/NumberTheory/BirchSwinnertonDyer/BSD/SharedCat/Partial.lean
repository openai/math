module
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Basic.ENNReal.Operations

/-!
# Partial lengths

For P3 compact comparison. `[PartialLength C]` gives:
* `AdmitsLen X` — a wide subcategory of the abelian category `C` (i.e., a strictly
  full subcategory closed under extensions, kernels and cokernels; not assumed
  closed under subobjects),
* `plen X : ℝ≥0∞` — a faithful additive length on this subcategory (extended
  by `∞`),
* `FinLen X` — the wide subcategory where that length is finite
  (implies `AdmitsLen X`),
* `flen X : ℝ` — the same length for use on finite objects (`toReal`).

`PartialPro` gives the main example, constant objects of the Pro category of
a category with extended length.

The two predicates have APIs e.g., given `hX : FinLen X` and `hY : FinLen Y`:
`hX.kernel f hY`, `hX.cokernel f hY`, `hX.image f hY`, `hX.iso e`,
`FinLen.of_isZero`, `FinLen.zero`, `FinLen.X₂ hSES hX hY`, `hX.retract`,
`hX.biprod hY`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits
open scoped ENNReal ZeroObject

universe v u
noncomputable section


/-- A faithful additive extended length on a wide abelian subcategory. -/
class PartialLength (C : Type u) [Category.{v} C] [Abelian C] where
  /-- Domain of the partial length. -/
  domain : C → Prop
  domain_iso {X Y} (e : X ≅ Y) : domain X → domain Y
  domain_kernel {X Y} (f : X ⟶ Y) : domain X → domain Y → domain (kernel f)
  domain_cokernel {X Y} (f : X ⟶ Y) : domain X → domain Y → domain (cokernel f)
  domain_X₂ {S : ShortComplex C} (h : S.ShortExact) :
    domain S.X₁ → domain S.X₃ → domain S.X₂
  /-- Partial length, extended by `∞`. -/
  val : C → ℝ≥0∞
  domain_of_ne_top {X} : val X ≠ ∞ → domain X
  iso' {X Y} (e : X ≅ Y) : val X = val Y
  zero_iff' {X} : val X = 0 ↔ IsZero X
  add' {S : ShortComplex C} (h : S.ShortExact) :
    domain S.X₁ → domain S.X₃ → val S.X₂ = val S.X₁ + val S.X₃

variable {C : Type u} [Category.{v} C] [Abelian C] [PartialLength C]
  {X Y : C} {S : ShortComplex C}

/-- The object is in the subcategory with (possibly infinite) length. -/
def AdmitsLen (X : C) : Prop := PartialLength.domain X

/-- Partial length, extended by `∞`. -/
def plen (X : C) : ℝ≥0∞ := PartialLength.val X

/-- Object has finite length. -/
def FinLen (X : C) : Prop := plen X ≠ ∞

/-- Real partial length (junk value `0` unless `FinLen`). -/
def flen (X : C) : ℝ := (plen X).toReal


lemma plen_iso (e : X ≅ Y) : plen X = plen Y := PartialLength.iso' e

lemma plen_eq_zero : plen X = 0 ↔ IsZero X := PartialLength.zero_iff'

lemma plen_of_isZero (h : IsZero X) : plen X = 0 := plen_eq_zero.mpr h

@[simp] lemma plen_zero : plen (0 : C) = 0 := plen_of_isZero (isZero_zero _)

lemma FinLen.ne_top (h : FinLen X) : plen X ≠ ∞ := h

lemma FinLen.admitsLen (h : FinLen X) : AdmitsLen X := PartialLength.domain_of_ne_top h

lemma FinLen.of_isZero (h : IsZero X) : FinLen X := by simp [FinLen, plen_of_isZero h]

@[simp] lemma FinLen.zero : FinLen (0 : C) := FinLen.of_isZero (isZero_zero _)

lemma FinLen.iso (h : FinLen X) (e : X ≅ Y) : FinLen Y := by
  rwa [FinLen, ← plen_iso e]

lemma FinLen.of_le (hY : FinLen Y) (h : plen X ≤ plen Y) : FinLen X :=
  ne_top_of_le_ne_top hY h

lemma plen_of_not_admitsLen (h : ¬ AdmitsLen X) : plen X = ∞ :=
  not_ne_iff.mp fun h' => h (FinLen.admitsLen h')


lemma AdmitsLen.iso (h : AdmitsLen X) (e : X ≅ Y) : AdmitsLen Y :=
  PartialLength.domain_iso e h

lemma AdmitsLen.of_isZero (h : IsZero X) : AdmitsLen X :=
  (FinLen.of_isZero h).admitsLen

@[simp] lemma AdmitsLen.zero : AdmitsLen (0 : C) := FinLen.zero.admitsLen

lemma AdmitsLen.kernel (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    AdmitsLen (kernel f) := PartialLength.domain_kernel f h h'

lemma AdmitsLen.cokernel (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    AdmitsLen (cokernel f) := PartialLength.domain_cokernel f h h'

lemma AdmitsLen.image (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    AdmitsLen (image f) :=
  (h'.kernel (cokernel.π f) (h.cokernel f h')).iso (Abelian.imageIsoImage f)

lemma AdmitsLen.retract (h : AdmitsLen Y) (r : Retract X Y) : AdmitsLen X :=
  (h.image (r.r ≫ r.i) h).iso (image.isoStrongEpiMono r.r r.i rfl).symm

lemma AdmitsLen.X₁ (s : S.ShortExact) (h : AdmitsLen S.X₂) (h' : AdmitsLen S.X₃) :
    AdmitsLen S.X₁ :=
  (h.kernel S.g h').iso ((kernelIsKernel _).conePointUniqueUpToIso s.fIsKernel)

lemma AdmitsLen.X₂ (s : S.ShortExact) (h : AdmitsLen S.X₁) (h' : AdmitsLen S.X₃) :
    AdmitsLen S.X₂ :=
  PartialLength.domain_X₂ s h h'


lemma AdmitsLen.X₃ (s : S.ShortExact) (h : AdmitsLen S.X₁) (h' : AdmitsLen S.X₂) :
    AdmitsLen S.X₃ :=
  (h.cokernel S.f h').iso ((cokernelIsCokernel _).coconePointUniqueUpToIso s.gIsCokernel)

/-- Additivity holds if one of the endpoints is in the domain.
(Just having the middle in the domain is insufficient.) -/
lemma plen_shortExact_left (s : S.ShortExact) (h : AdmitsLen S.X₁) :
    plen S.X₂ = plen S.X₁ + plen S.X₃ := by
  by_cases h' : AdmitsLen S.X₃
  · exact PartialLength.add' s h h'
  · rw [plen_of_not_admitsLen h', add_top]
    exact plen_of_not_admitsLen fun H => h' (.X₃ s h H)

lemma plen_shortExact_right (s : S.ShortExact) (h : AdmitsLen S.X₃) :
    plen S.X₂ = plen S.X₁ + plen S.X₃ := by
  by_cases h' : AdmitsLen S.X₁
  · exact plen_shortExact_left s h'
  · rw [plen_of_not_admitsLen h', top_add]
    exact plen_of_not_admitsLen fun H => h' (.X₁ s H h)

lemma plen_le_shortExact (s : S.ShortExact) :
    plen S.X₂ ≤ plen S.X₁ + plen S.X₃ := by
  by_cases h : AdmitsLen S.X₁
  · exact (plen_shortExact_left s h).le
  · simp [plen_of_not_admitsLen h]


lemma plen_of_mono (f : X ⟶ Y) [Mono f] (h : AdmitsLen X) :
    plen Y = plen X + plen (cokernel f) :=
  plen_shortExact_left (.mk (ShortComplex.exact_cokernel f)) h

lemma plen_of_epi (f : X ⟶ Y) [Epi f] (h : AdmitsLen Y) :
    plen X = plen (kernel f) + plen Y :=
  plen_shortExact_right (.mk (ShortComplex.exact_kernel f)) h

lemma plen_le_of_mono (f : X ⟶ Y) [Mono f] (h : AdmitsLen X) :
    plen X ≤ plen Y :=
  le_self_add.trans_eq (plen_of_mono f h).symm

lemma plen_le_of_epi (f : X ⟶ Y) [Epi f] (h : AdmitsLen Y) :
    plen Y ≤ plen X :=
  le_add_self.trans_eq (plen_of_epi f h).symm

lemma plen_le_of_retract (r : Retract X Y) : plen X ≤ plen Y := by
  by_cases h : AdmitsLen Y
  · exact plen_le_of_mono r.i (h.retract r)
  · simp [plen_of_not_admitsLen h]


lemma plen_kernel_image_of (f : X ⟶ Y) (h : AdmitsLen (image f)) :
    plen X = plen (kernel f) + plen (image f) := by
  rw [← plen_iso (Abelian.coimageIsoImage' f)]
  exact plen_shortExact_right (.mk (ShortComplex.exact_cokernel (kernel.ι f)))
    (h.iso (Abelian.coimageIsoImage' f).symm)

lemma plen_image_cokernel_of (f : X ⟶ Y) (h : AdmitsLen (image f)) :
    plen Y = plen (image f) + plen (cokernel f) := by
  rw [← plen_iso (Abelian.imageIsoImage f)]
  exact plen_shortExact_left (.mk (ShortComplex.exact_kernel (cokernel.π f)))
    (h.iso (Abelian.imageIsoImage f).symm)

lemma plen_kernel_image (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    plen X = plen (kernel f) + plen (image f) :=
  plen_kernel_image_of f (h.image f h')

lemma plen_image_cokernel (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    plen Y = plen (image f) + plen (cokernel f) :=
  plen_image_cokernel_of f (h.image f h')

lemma plen_add_cokernel (f : X ⟶ Y) (h : AdmitsLen X) (h' : AdmitsLen Y) :
    plen X + plen (cokernel f) = plen (kernel f) + plen Y := by
  rw [plen_kernel_image f h h', add_assoc, ← plen_image_cokernel f h h']


lemma plen_exact_of (s : S.Exact) (h : AdmitsLen (image S.g)) :
    plen S.X₂ = plen (image S.f) + plen (image S.g) := by
  have e : image S.f ≅ kernel S.g :=
    s.isLimitImage'.conePointUniqueUpToIso (limit.isLimit _)
  rw [plen_iso e, ← plen_kernel_image_of _ h]

lemma plen_exact (s : S.Exact) (h : AdmitsLen S.X₂) (h' : AdmitsLen S.X₃) :
    plen S.X₂ = plen (image S.f) + plen (image S.g) :=
  plen_exact_of s (h.image _ h')

lemma FinLen.of_mono (f : X ⟶ Y) [Mono f] (h : AdmitsLen X) (h' : FinLen Y) :
    FinLen X := h'.of_le (plen_le_of_mono f h)

lemma FinLen.of_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : AdmitsLen Y) :
    FinLen Y := h.of_le (plen_le_of_epi f h')

lemma FinLen.retract (h : FinLen Y) (r : Retract X Y) : FinLen X :=
  h.of_le (plen_le_of_retract r)

lemma FinLen.kernel_of (f : X ⟶ Y) (h : FinLen X) (h' : AdmitsLen Y) :
    FinLen (kernel f) :=
  h.of_mono (kernel.ι _) (h.admitsLen.kernel _ h')

lemma FinLen.kernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    FinLen (kernel f) :=
  h.kernel_of f h'.admitsLen


lemma FinLen.cokernel_of (f : X ⟶ Y) (h : AdmitsLen X) (h' : FinLen Y) :
    FinLen (cokernel f) :=
  h'.of_epi (cokernel.π _) (h.cokernel _ h'.admitsLen)

lemma FinLen.cokernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    FinLen (cokernel f) :=
  h'.cokernel_of f h.admitsLen

lemma FinLen.image_left (f : X ⟶ Y) (h : FinLen X) (h' : AdmitsLen Y) :
    FinLen (image f) :=
  h.of_epi (factorThruImage _) (h.admitsLen.image _ h')

lemma FinLen.image_right (f : X ⟶ Y) (h : AdmitsLen X) (h' : FinLen Y) :
    FinLen (image f) :=
  h'.of_mono (image.ι _) (h.image _ h'.admitsLen)

lemma FinLen.image (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    FinLen (image f) :=
  h.image_left f h'.admitsLen

lemma FinLen.X₁ (s : S.ShortExact) (h : FinLen S.X₂) (h' : FinLen S.X₃) :
    FinLen S.X₁ := by
  have := s.mono_f
  exact h.of_mono S.f (.X₁ s h.admitsLen h'.admitsLen)


lemma FinLen.X₂ (s : S.ShortExact) (h : FinLen S.X₁) (h' : FinLen S.X₃) :
    FinLen S.X₂ := by
  simp [FinLen, plen_shortExact_left s h.admitsLen, h.ne_top, h'.ne_top]

lemma FinLen.X₃ (s : S.ShortExact) (h : FinLen S.X₁) (h' : FinLen S.X₂) :
    FinLen S.X₃ := by
  have := s.epi_g
  exact h'.of_epi S.g (.X₃ s h.admitsLen h'.admitsLen)

lemma finLen_iff_of_cokernel (f : X ⟶ Y) (h : FinLen X) (h' : AdmitsLen Y) :
    FinLen Y ↔ FinLen (cokernel f) := by
  simp [FinLen, plen_image_cokernel f h.admitsLen h', (h.image_left f h').ne_top]

lemma finLen_iff_of_kernel (f : X ⟶ Y) (h : AdmitsLen X) (h' : FinLen Y) :
    FinLen X ↔ FinLen (kernel f) := by
  simp [FinLen, plen_kernel_image f h h'.admitsLen, (h'.image_right f h).ne_top]


lemma AdmitsLen.biprod (h : AdmitsLen X) (h' : AdmitsLen Y) : AdmitsLen (X ⊞ Y) :=
  .X₂ (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact h h'

@[simp] lemma admitsLen_biprod :
    AdmitsLen (X ⊞ Y) ↔ AdmitsLen X ∧ AdmitsLen Y :=
  ⟨fun h => ⟨h.retract ⟨biprod.inl, biprod.fst, by simp⟩,
    h.retract ⟨biprod.inr, biprod.snd, by simp⟩⟩, fun h => h.1.biprod h.2⟩

@[simp] lemma plen_biprod (X Y : C) :
    plen (X ⊞ Y) = plen X + plen Y := by
  by_cases h : AdmitsLen X
  · exact plen_shortExact_left
      (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact h
  · rw [plen_of_not_admitsLen h, top_add]
    exact plen_of_not_admitsLen fun H => h (admitsLen_biprod.mp H).1

@[simp] lemma finLen_biprod : FinLen (X ⊞ Y) ↔ FinLen X ∧ FinLen Y := by
  simp only [FinLen, plen_biprod, ENNReal.add_ne_top]

lemma FinLen.biprod (h : FinLen X) (h' : FinLen Y) : FinLen (X ⊞ Y) :=
  finLen_biprod.mpr ⟨h, h'⟩


lemma flen_iso (e : X ≅ Y) : flen X = flen Y := by simp [flen, plen_iso e]

lemma flen_nonneg (X : C) : 0 ≤ flen X := ENNReal.toReal_nonneg

lemma flen_of_isZero (h : IsZero X) : flen X = 0 := by
  simp [flen, plen_of_isZero h]

@[simp] lemma flen_zero : flen (0 : C) = 0 := flen_of_isZero (isZero_zero _)

lemma flen_eq_zero (h : FinLen X) : flen X = 0 ↔ IsZero X := by
  rw [flen, ENNReal.toReal_eq_zero_iff, or_iff_left h.ne_top, plen_eq_zero]

lemma ofReal_flen (h : FinLen X) : ENNReal.ofReal (flen X) = plen X :=
  ENNReal.ofReal_toReal h

lemma flen_shortExact (s : S.ShortExact) (h : FinLen S.X₁) (h' : FinLen S.X₃) :
    flen S.X₂ = flen S.X₁ + flen S.X₃ := by
  rw [flen, plen_shortExact_left s h.admitsLen]
  exact ENNReal.toReal_add h h'

lemma flen_biprod (h : FinLen X) (h' : FinLen Y) :
    flen (X ⊞ Y) = flen X + flen Y := by
  rw [flen, plen_biprod]
  exact ENNReal.toReal_add h h'

lemma flen_kernel_image (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    flen X = flen (kernel f) + flen (image f) := by
  rw [flen, plen_kernel_image f h.admitsLen h'.admitsLen]
  exact ENNReal.toReal_add (h.kernel _ h') (h.image _ h')


lemma flen_image_cokernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    flen Y = flen (image f) + flen (cokernel f) := by
  rw [flen, plen_image_cokernel f h.admitsLen h'.admitsLen]
  exact ENNReal.toReal_add (h.image _ h') (h.cokernel _ h')

lemma flen_add_cokernel (f : X ⟶ Y) (h : FinLen X) (h' : FinLen Y) :
    flen X + flen (cokernel f) = flen (kernel f) + flen Y := by
  rw [flen_kernel_image f h h', add_assoc, ← flen_image_cokernel f h h']

lemma flen_exact (s : S.Exact) (h₁ : FinLen S.X₁) (h₂ : FinLen S.X₂) (h₃ : FinLen S.X₃) :
    flen S.X₂ = flen (image S.f) + flen (image S.g) := by
  rw [flen, plen_exact s h₂.admitsLen h₃.admitsLen]
  exact ENNReal.toReal_add (h₁.image _ h₂) (h₂.image _ h₃)

lemma flen_le_of_mono (f : X ⟶ Y) [Mono f] (h : FinLen X) (h' : FinLen Y) :
    flen X ≤ flen Y :=
  ENNReal.toReal_mono h' (plen_le_of_mono f h.admitsLen)

lemma flen_le_of_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : FinLen Y) :
    flen Y ≤ flen X :=
  ENNReal.toReal_mono h (plen_le_of_epi f h'.admitsLen)


lemma flen_of_mono (f : X ⟶ Y) [Mono f] (h : FinLen X) (h' : FinLen Y) :
    flen Y = flen X + flen (cokernel f) :=
  flen_shortExact (.mk (ShortComplex.exact_cokernel f)) h (h.cokernel f h')

lemma flen_of_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : FinLen Y) :
    flen X = flen (kernel f) + flen Y :=
  flen_shortExact (.mk (ShortComplex.exact_kernel f)) (h.kernel f h') h'

lemma isIso_of_flen_mono (f : X ⟶ Y) [Mono f] (h : FinLen X) (h' : FinLen Y)
    (hle : flen Y ≤ flen X) : IsIso f := by
  rw [flen_of_mono f h h', add_le_iff_nonpos_right] at hle
  have := Preadditive.epi_of_isZero_cokernel f
    ((flen_eq_zero (h.cokernel _ h')).mp (hle.antisymm (flen_nonneg _)))
  exact isIso_of_mono_of_epi f

lemma isIso_of_flen_epi (f : X ⟶ Y) [Epi f] (h : FinLen X) (h' : FinLen Y)
    (hle : flen X ≤ flen Y) : IsIso f := by
  rw [flen_of_epi f h h', add_le_iff_nonpos_left] at hle
  have := Preadditive.mono_of_isZero_kernel f
    ((flen_eq_zero (h.kernel _ h')).mp (hle.antisymm (flen_nonneg _)))
  exact isIso_of_mono_of_epi f

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
