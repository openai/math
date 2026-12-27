module

import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Exact pairs of maps

Unbundled convenience API for exactness and short exactness of a composable
pair. For complexes and modules see also `OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory

open Limits

variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z X' Y' Z' : C}

section
variable [HasZeroMorphisms C] [HasZeroMorphisms D]

/-- A composable pair exact at the middle term. -/
structure ExactPair (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  zero : f ≫ g = 0
  exact : (ShortComplex.mk f g zero).Exact

attribute [reassoc] ExactPair.zero

/-- A composable pair which is a short exact sequence. -/
structure IsSES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop extends ExactPair f g where
  mono : Mono f
  epi : Epi g

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The exact pair as short complex. -/
abbrev ExactPair.sc (h : ExactPair f g) := ShortComplex.mk f g h.zero

lemma IsSES.shortExact (h : IsSES f g) : h.sc.ShortExact :=
  .mk' h.exact h.mono h.epi

lemma ShortComplex.Exact.pair {S : ShortComplex C} (h : S.Exact) : ExactPair S.f S.g :=
  ⟨S.zero, h⟩

lemma ShortComplex.ShortExact.ses {S : ShortComplex C} (h : S.ShortExact) :
    IsSES S.f S.g :=
  ⟨h.exact.pair, h.mono_f, h.epi_g⟩

lemma ExactPair.map (h : ExactPair f g) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ExactPair (F.map f) (F.map g) :=
  (h.exact.map F).pair

lemma IsSES.map (h : IsSES f g) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsSES (F.map f) (F.map g) :=
  (h.shortExact.map_of_exact F).ses

lemma ExactPair.op (h : ExactPair f g) : ExactPair g.op f.op :=
  h.exact.op.pair

lemma IsSES.op (h : IsSES f g) : IsSES g.op f.op :=
  h.shortExact.op.ses

lemma ExactPair.unop {A B E : Cᵒᵖ} {f : A ⟶ B} {g : B ⟶ E} (h : ExactPair f g) :
    ExactPair g.unop f.unop :=
  h.exact.unop.pair

lemma IsSES.unop {A B E : Cᵒᵖ} {f : A ⟶ B} {g : B ⟶ E} (h : IsSES f g) :
    IsSES g.unop f.unop :=
  h.shortExact.unop.ses

variable {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

lemma ExactPair.of_iso (h : ExactPair f g) (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : a.hom ≫ f' = f ≫ b.hom) (hg : b.hom ≫ g' = g ≫ c.hom) :
    ExactPair f' g' := by
  refine ⟨?_, ShortComplex.exact_of_iso (by exact ShortComplex.isoMk a b c hf hg) h.exact⟩
  rw [← cancel_epi a.hom, ← Category.assoc, hf, Category.assoc, hg, h.zero_assoc, comp_zero, zero_comp]

lemma IsSES.of_iso (h : IsSES f g) (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    (hf : a.hom ≫ f' = f ≫ b.hom) (hg : b.hom ≫ g' = g ≫ c.hom) :
    IsSES f' g' := by
  have e : h.sc ≅ (h.toExactPair.of_iso a b c hf hg).sc :=
    ShortComplex.isoMk a b c hf hg
  exact (ShortComplex.shortExact_of_iso e h.shortExact).ses

/-- Morphism of the corresponding short complexes. -/
abbrev ExactPair.hom (h : ExactPair f g) (h' : ExactPair f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    h.sc ⟶ h'.sc :=
  ShortComplex.homMk a b c hf hg

end

variable [Abelian C] {f : X ⟶ Y} {g : Y ⟶ Z}

namespace ExactPair

lemma of_isKernel (w : f ≫ g = 0) (h : IsLimit (KernelFork.ofι f w)) :
    ExactPair f g :=
  ⟨w, ShortComplex.exact_of_f_is_kernel _ h⟩

lemma of_isCokernel (w : f ≫ g = 0) (h : IsColimit (CokernelCofork.ofπ g w)) :
    ExactPair f g :=
  ⟨w, ShortComplex.exact_of_g_is_cokernel _ h⟩

lemma kernel (g : Y ⟶ Z) : ExactPair (kernel.ι g) g :=
  .of_isKernel (kernel.condition g) (kernelIsKernel g)

lemma cokernel (f : X ⟶ Y) : ExactPair f (cokernel.π f) :=
  .of_isCokernel (cokernel.condition f) (cokernelIsCokernel f)

variable (h : ExactPair f g)
include h

lemma mono_iff : Mono g ↔ f = 0 :=
  h.exact.mono_g_iff

lemma epi_iff : Epi f ↔ g = 0 :=
  h.exact.epi_f_iff

lemma isZero_iff : IsZero Y ↔ f = 0 ∧ g = 0 :=
  h.exact.isZero_X₂_iff

lemma isZero (hX : IsZero X) (hZ : IsZero Z) : IsZero Y :=
  h.exact.isZero_of_both_isZero hX hZ

lemma comp_eq_zero {a : X' ⟶ Y} {b : Y ⟶ Z'}
    (ha : a ≫ g = 0) (hb : f ≫ b = 0) : a ≫ b = 0 :=
  h.exact.comp_eq_zero ha hb

/-- Exact with mono first map implies kernel. -/
def isKernel [Mono f] : IsLimit (KernelFork.ofι f h.zero) :=
  h.exact.fIsKernel

/-- Exact with epi second map implies cokernel. -/
def isCokernel [Epi g] : IsColimit (CokernelCofork.ofπ g h.zero) :=
  h.exact.gIsCokernel

/-- Kernel lift. -/
def lift [Mono f] (k : X' ⟶ Y) (hk : k ≫ g = 0) : X' ⟶ X :=
  h.exact.lift k hk

@[reassoc] lemma lift_f [Mono f] (k : X' ⟶ Y) (hk : k ≫ g = 0) :
    h.lift k hk ≫ f = k :=
  h.exact.lift_f k hk

/-- Cokernel descent. -/
def desc [Epi g] (k : Y ⟶ X') (hk : f ≫ k = 0) : Z ⟶ X' :=
  h.exact.desc k hk

@[reassoc] lemma g_desc [Epi g] (k : Y ⟶ X') (hk : f ≫ k = 0) :
    g ≫ h.desc k hk = k :=
  h.exact.g_desc k hk

end ExactPair

lemma exactPair_iff {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    [Epi a] [IsIso b] [Mono c]
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) :
    ExactPair f g ↔ ExactPair f' g' := by
  have z : f ≫ g = 0 ↔ f' ≫ g' = 0 := by
    rw [← cancel_mono c, ← cancel_epi a (g := f' ≫ g'), Category.assoc,
      ← Category.assoc a, hf, Category.assoc, hg, zero_comp, comp_zero]
  by_cases h : f ≫ g = 0
  · have h' := z.mp h
    let φ : ShortComplex.mk f g h ⟶ ShortComplex.mk f' g' h' :=
      ShortComplex.homMk a b c hf hg
    have : Epi φ.τ₁ := inferInstanceAs (Epi a)
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso b)
    have : Mono φ.τ₃ := inferInstanceAs (Mono c)
    have e := ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ
    exact ⟨fun t ↦ ⟨h', e.mp t.exact⟩, fun t ↦ ⟨h, e.mpr t.exact⟩⟩
  · exact iff_of_false (fun w ↦ h w.zero) (fun w ↦ h (z.mpr w.zero))

lemma exactPair_epi_comp_iff (a : X' ⟶ X) [Epi a] :
    ExactPair (a ≫ f) g ↔ ExactPair f g :=
  exactPair_iff a (𝟙 _) (𝟙 _) (by simp) (by simp)

lemma exactPair_comp_mono_iff (b : Z ⟶ Z') [Mono b] :
    ExactPair f (g ≫ b) ↔ ExactPair f g :=
  (exactPair_iff (𝟙 _) (𝟙 _) b (by simp) (by simp)).symm

namespace IsSES

lemma kernel (g : Y ⟶ Z) [Epi g] : IsSES (kernel.ι g) g :=
  ⟨.kernel g, inferInstance, inferInstance⟩

lemma cokernel (f : X ⟶ Y) [Mono f] : IsSES f (cokernel.π f) :=
  ⟨.cokernel f, inferInstance, inferInstance⟩

variable (h : IsSES f g)

/-- Kernel of a short exact sequence. -/
def isKernel : IsLimit (KernelFork.ofι f h.zero) :=
  letI := h.mono
  h.toExactPair.isKernel

/-- Cokernel of a short exact sequence. -/
def isCokernel : IsColimit (CokernelCofork.ofπ g h.zero) :=
  letI := h.epi
  h.toExactPair.isCokernel

/-- Kernel lift. -/
def lift (k : X' ⟶ Y) (hk : k ≫ g = 0) : X' ⟶ X :=
  letI := h.mono
  h.toExactPair.lift k hk

@[reassoc] lemma lift_f (k : X' ⟶ Y) (hk : k ≫ g = 0) :
    h.lift k hk ≫ f = k :=
  letI := h.mono
  h.toExactPair.lift_f k hk

/-- Cokernel descent. -/
def desc (k : Y ⟶ X') (hk : f ≫ k = 0) : Z ⟶ X' :=
  letI := h.epi
  h.toExactPair.desc k hk

@[reassoc] lemma g_desc (k : Y ⟶ X') (hk : f ≫ k = 0) :
    g ≫ h.desc k hk = k :=
  letI := h.epi
  h.toExactPair.g_desc k hk

include h

lemma isIso_f_iff : IsIso f ↔ IsZero Z :=
  h.shortExact.isIso_f_iff

lemma isIso_g_iff : IsIso g ↔ IsZero X :=
  h.shortExact.isIso_g_iff

lemma isIso_middle {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} (h' : IsSES f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)
    [IsIso a] [IsIso c] : IsIso b :=
  ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
    (h.toExactPair.hom h'.toExactPair a b c hf hg) h.shortExact h'.shortExact
    (inferInstanceAs (IsIso a)) (inferInstanceAs (IsIso c))

end IsSES

section
variable [Abelian D] (F : C ⥤ D)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]

lemma exactPair_map_iff : ExactPair (F.map f) (F.map g) ↔ ExactPair f g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map F⟩
  have w : f ≫ g = 0 := F.map_injective (by rw [F.map_comp, h.zero, F.map_zero])
  exact ⟨w, (ShortComplex.exact_map_iff_of_faithful _ F).mp h.exact⟩

lemma isSES_map_iff : IsSES (F.map f) (F.map g) ↔ IsSES f g :=
  ⟨fun h ↦ ⟨(exactPair_map_iff F).mp h.toExactPair,
    F.mono_of_mono_map h.mono, F.epi_of_epi_map h.epi⟩,
    fun h ↦ h.map F⟩

end

section
variable {J : Type*} [Category* J] {A B E : J ⥤ C} {i : A ⟶ B} {p : B ⟶ E}

lemma ExactPair.app (h : ExactPair i p) (j : J) : ExactPair (i.app j) (p.app j) :=
  h.map ((evaluation J C).obj j)

lemma IsSES.app (h : IsSES i p) (j : J) : IsSES (i.app j) (p.app j) :=
  h.map ((evaluation J C).obj j)

lemma ExactPair.of_app (h : ∀ j, ExactPair (i.app j) (p.app j)) : ExactPair i p := by
  have w : i ≫ p = 0 := by ext j; exact (h j).zero
  let S := ShortComplex.mk i p w
  refine ⟨w, ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro j
  have he : (S.map ((evaluation J C).obj j)).Exact := (h j).exact
  rw [ShortComplex.exact_iff_isZero_homology] at he
  exact he.of_iso (S.mapHomologyIso ((evaluation J C).obj j)).symm

lemma IsSES.of_app (h : ∀ j, IsSES (i.app j) (p.app j)) : IsSES i p :=
  ⟨.of_app fun j ↦ (h j).toExactPair,
   (NatTrans.mono_iff_mono_app _).mpr fun j ↦ (h j).mono,
   (NatTrans.epi_iff_epi_app _).mpr fun j ↦ (h j).epi⟩

end

namespace ExactPair

open ComposableArrows

variable {W W' : C} {k : Z ⟶ W} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {k' : Z' ⟶ W'}

lemma four_mono' (e : ExactPair g k) (e' : ExactPair f' g') (z : f ≫ g = 0)
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (d : W ⟶ W')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (hk : c ≫ k' = k ≫ d)
    (ha : Epi a) (hb : Mono b) (hd : Mono d) : Mono c := by
  let φ : mk₃ f g k ⟶ mk₃ f' g' k' := homMk₃ a b c d hf.symm hg.symm hk.symm
  exact Abelian.mono_of_epi_of_mono_of_mono' φ z
    e.exact.exact_toComposableArrows e'.exact.exact_toComposableArrows ha hb hd

lemma four_epi' (e : ExactPair g k) (e' : ExactPair f' g') (z' : g' ≫ k' = 0)
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (d : W ⟶ W')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (hk : c ≫ k' = k ≫ d)
    (ha : Epi a) (hc : Epi c) (hd : Mono d) : Epi b := by
  let φ : mk₃ f g k ⟶ mk₃ f' g' k' := homMk₃ a b c d hf.symm hg.symm hk.symm
  exact Abelian.epi_of_epi_of_epi_of_mono' φ
    e.exact.exact_toComposableArrows e'.exact.exact_toComposableArrows z' ha hc hd

section
variable (e₁ : ExactPair f g) (e₂ : ExactPair g k)
  (e₁' : ExactPair f' g') (e₂' : ExactPair g' k')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (d : W ⟶ W')
  (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (hk : c ≫ k' = k ≫ d)
include e₁ e₂ e₁' e₂' hf hg hk
-- symmetric convenient wrappers

lemma four_mono (ha : Epi a) (hb : Mono b) (hd : Mono d) : Mono c := by
  let φ : mk₃ f g k ⟶ mk₃ f' g' k' := homMk₃ a b c d hf.symm hg.symm hk.symm
  exact Abelian.mono_of_epi_of_mono_of_mono φ
    (exact_of_δ₀ e₁.exact.exact_toComposableArrows e₂.exact.exact_toComposableArrows)
    (exact_of_δ₀ e₁'.exact.exact_toComposableArrows e₂'.exact.exact_toComposableArrows)
    ha hb hd

lemma four_epi (ha : Epi a) (hc : Epi c) (hd : Mono d) : Epi b := by
  let φ : mk₃ f g k ⟶ mk₃ f' g' k' := homMk₃ a b c d hf.symm hg.symm hk.symm
  exact Abelian.epi_of_epi_of_epi_of_mono φ
    (exact_of_δ₀ e₁.exact.exact_toComposableArrows e₂.exact.exact_toComposableArrows)
    (exact_of_δ₀ e₁'.exact.exact_toComposableArrows e₂'.exact.exact_toComposableArrows)
    ha hc hd

end

lemma five {V V' : C} {l : W ⟶ V} {l' : W' ⟶ V'}
    (e₁ : ExactPair f g) (e₂ : ExactPair g k) (e₃ : ExactPair k l)
    (e₁' : ExactPair f' g') (e₂' : ExactPair g' k') (e₃' : ExactPair k' l')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z') (d : W ⟶ W') (e : V ⟶ V')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)
    (hk : c ≫ k' = k ≫ d) (hl : d ≫ l' = l ≫ e)
    (ha : Epi a) (hb : IsIso b) (hd : IsIso d) (he : Mono e) :
    IsIso c := by
  have := e₁.four_mono e₂ e₁' e₂' a b c d hf hg hk ha inferInstance inferInstance
  have := e₂.four_epi e₃ e₂' e₃' b c d e hg hk hl inferInstance inferInstance he
  exact isIso_of_mono_of_epi c

end ExactPair
end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory
