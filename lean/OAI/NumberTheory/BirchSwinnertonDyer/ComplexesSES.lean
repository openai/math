module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import OAI.NumberTheory.BirchSwinnertonDyer.Classes
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Short exact sequences of complexes

Also some linearity lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace HomologicalComplex
open _root_.HomologicalComplex

variable {R : Type*} [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

section
variable (a : R) (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]

lemma homologyMap_smul : homologyMap (a • φ) i = a • homologyMap φ i :=
  ShortComplex.homologyMap_smul ((shortComplexFunctor C c i).map φ) a

lemma cyclesMap_smul : cyclesMap (a • φ) i = a • cyclesMap φ i :=
  ShortComplex.cyclesMap_smul ((shortComplexFunctor C c i).map φ) a

lemma opcyclesMap_smul : opcyclesMap (a • φ) i = a • opcyclesMap φ i :=
  ShortComplex.opcyclesMap_smul ((shortComplexFunctor C c i).map φ) a

end

variable [CategoryWithHomology C]

instance (i : ι) : Functor.Linear R (homologyFunctor C c i) where
  map_smul f a := homologyMap_smul a f i

instance (i : ι) : Functor.Linear R (cyclesFunctor C c i) where
  map_smul f a := cyclesMap_smul a f i

instance (i : ι) : Functor.Linear R (opcyclesFunctor C c i) where
  map_smul f a := opcyclesMap_smul a f i

end HomologicalComplex

open _root_.HomologicalComplex HomologicalComplex in
lemma HomologicalComplex.homologyMap_square
    {D : Type*} [Category* D] [Abelian D]
    {ι : Type*} {s : ComplexShape ι}
    {A B C E : HomologicalComplex D s}
    {a : A ⟶ B} {b : B ⟶ E} {c : A ⟶ C} {d : C ⟶ E}
    (h : a ≫ b = c ≫ d) (i : ι) :
    homologyMap a i ≫ homologyMap b i = homologyMap c i ≫ homologyMap d i := by
  rw [← homologyMap_comp, ← homologyMap_comp, h]

namespace CategoryTheory
open _root_.HomologicalComplex HomologicalComplex

section
variable {D : Type*} [Category* D] [Abelian D]
  {ι : Type*} {s : ComplexShape ι}
  {A B C : HomologicalComplex D s} {u : A ⟶ B} {v : B ⟶ C}

lemma ExactPair.f (h : ExactPair u v) (i : ι) : ExactPair (u.f i) (v.f i) :=
  h.map (eval D s i)

lemma IsSES.f (h : IsSES u v) (i : ι) : IsSES (u.f i) (v.f i) :=
  h.map (eval D s i)

lemma ExactPair.of_f (h : ∀ i, ExactPair (u.f i) (v.f i)) : ExactPair u v :=
  ⟨by ext i; exact (h i).zero,
   exact_of_degreewise_exact _ fun i ↦ (h i).exact⟩

lemma IsSES.of_f (h : ∀ i, IsSES (u.f i) (v.f i)) : IsSES u v := by
  have w : u ≫ v = 0 := by ext i; exact (h i).zero
  exact (shortExact_of_degreewise_shortExact (ShortComplex.mk u v w)
    (fun i ↦ (h i).shortExact)).ses

end

namespace IsSES

section
variable {D : Type*} [Category* D] [Abelian D]
  {A B C : CochainComplex D ℤ}
  {f : A ⟶ B} {g : B ⟶ C} (h : IsSES f g)

/-- Connecting homomorphism with flexible indices. -/
def δ' (i j : ℤ) (hij : i + 1 = j) : C.homology i ⟶ A.homology j :=
  h.shortExact.δ i j hij

/-- Connecting homomorphism. -/
abbrev δ (i : ℤ) : C.homology i ⟶ A.homology (i+1) := h.δ' i (i+1) rfl

lemma exact₁' (i j : ℤ) (hij : i + 1 = j) : ExactPair (h.δ' i j hij) (homologyMap f j) :=
  (h.shortExact.homology_exact₁ i j hij).pair

include h in
lemma exact₂ (i : ℤ) : ExactPair (homologyMap f i) (homologyMap g i) :=
  (h.shortExact.homology_exact₂ i).pair

lemma exact₃' (i j : ℤ) (hij : i + 1 = j) : ExactPair (homologyMap g i) (h.δ' i j hij) :=
  (h.shortExact.homology_exact₃ i j hij).pair

lemma exact₁ (i : ℤ) : ExactPair (h.δ i) (homologyMap f (i+1)) :=
  h.exact₁' i _ rfl

lemma exact₃ (i : ℤ) : ExactPair (homologyMap g i) (h.δ i) :=
  h.exact₃' i _ rfl

variable {A' B' C' : CochainComplex D ℤ}
  {f' : A' ⟶ B'} {g' : B' ⟶ C'} (h' : IsSES f' g')
  (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
  (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)

include b hf hg

lemma δ'_natural (i j : ℤ) (hij : i + 1 = j) :
    homologyMap c i ≫ h'.δ' i j hij = h.δ' i j hij ≫ homologyMap a j :=
  (HomologySequence.δ_naturality
    (ShortComplex.homMk a b c hf hg : h.sc ⟶ h'.sc) h.shortExact h'.shortExact i j hij).symm

lemma δ_natural (i : ℤ) :
    homologyMap c i ≫ h'.δ i = h.δ i ≫ homologyMap a (i+1) :=
  h.δ'_natural h' a b c hf hg i _ rfl

end

section
variable {D : Type*} [Category* D] [Abelian D]
  {J : Type*} [Category* J]
  {A B C : J ⥤ CochainComplex D ℤ}
  {f : A ⟶ B} {g : B ⟶ C} (h : IsSES f g)

open _root_.CategoryTheory.Functor

/-- Connecting homomorphism of SES of functors into complexes. -/
def δNat' (i j : ℤ) (hij : i + 1 = j) :
    C ⋙ homologyFunctor D _ i ⟶ A ⋙ homologyFunctor D _ j where
  app k := (h.app k).δ' i j hij
  naturality k l u := (h.app k).δ'_natural (h.app l) (A.map u) (B.map u) (C.map u)
    (f.naturality u) (g.naturality u) i j hij

/-- Connecting homomorphism of SES of functors into complexes. -/
abbrev δNat (i : ℤ) := h.δNat' i (i+1) rfl

lemma δNat'_app (i j : ℤ) (hij : i + 1 = j) (k : J) :
    (h.δNat' i j hij).app k = (h.app k).δ' i j hij := rfl

lemma δNat_app (i : ℤ) (k : J) :
    (h.δNat i).app k = (h.app k).δ i := rfl

lemma exactNat₁' (i j : ℤ) (hij : i + 1 = j) :
    ExactPair (h.δNat' i j hij) (whiskerRight f (homologyFunctor D _ j)) :=
  .of_app fun k ↦ (h.app k).exact₁' i j hij

include h in
lemma exactNat₂ (i : ℤ) :
    ExactPair (whiskerRight f (homologyFunctor D _ i))
      (whiskerRight g (homologyFunctor D _ i)) :=
  .of_app fun k ↦ (h.app k).exact₂ i

lemma exactNat₃' (i j : ℤ) (hij : i + 1 = j) :
    ExactPair (whiskerRight g (homologyFunctor D _ i)) (h.δNat' i j hij) :=
  .of_app fun k ↦ (h.app k).exact₃' i j hij

lemma exactNat₁ (i : ℤ) :
    ExactPair (h.δNat i) (whiskerRight f (homologyFunctor D _ (i+1))) :=
  h.exactNat₁' i _ rfl

lemma exactNat₃ (i : ℤ) :
    ExactPair (whiskerRight g (homologyFunctor D _ i)) (h.δNat i) :=
  h.exactNat₃' i _ rfl

end
end IsSES

universe u v
variable {R : Type u} [Ring R]

section
variable {A B C : ModuleCat.{v} R}
  {f : A ⟶ B} {g : B ⟶ C}

open ShortComplex.ShortExact

lemma ExactPair.ex (h : ExactPair f g) : Function.Exact f g :=
  (moduleCat_exact_iff_function_exact _).mp h.exact

lemma ExactPair.of_module (h : Function.Exact f g) : ExactPair f g :=
  ⟨by ext x; exact h.apply_apply_eq_zero x,
   (moduleCat_exact_iff_function_exact _).mpr h⟩

lemma IsSES.inj (h : IsSES f g) : Function.Injective f :=
  h.shortExact.moduleCat_injective_f

lemma IsSES.surj (h : IsSES f g) : Function.Surjective g :=
  h.shortExact.moduleCat_surjective_g

lemma IsSES.of_module (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) : IsSES f g :=
  ⟨.of_module he, (ModuleCat.mono_iff_injective f).mpr hf,
    (ModuleCat.epi_iff_surjective g).mpr hg⟩

end

namespace IsSES

open ShortComplex.ShortExact

variable {A B C : CochainComplex (ModuleCat.{v} R) ℤ}
  {f : A ⟶ B} {g : B ⟶ C} (h : IsSES f g)

include h in
lemma cycle_of_lift (i j : ℤ) (y : B.X i)
    (z : A.X j) (hz : f.f j z = B.d i j y) :
    A.d j (j+1) z = 0 :=
  d_eq_zero_of_f_eq_d_apply h.shortExact i j y z hz (j+1)

lemma δ'_cls (i j : ℤ) (hij : i + 1 = j)
    (x : C.X i) (hx : C.d i (i+1) x = 0)
    (y : B.X i) (hy : g.f i y = x)
    (z : A.X j) (hz : f.f j z = B.d i j y) :
    h.δ' i j hij (C.cls i x hx) = A.cls j z (h.cycle_of_lift i j y z hz) :=
  h.shortExact.δ_cls i j hij x hx y hy z hz

lemma δ_cls (i : ℤ)
    (x : C.X i) (hx : C.d i (i+1) x = 0)
    (y : B.X i) (hy : g.f i y = x)
    (z : A.X (i+1)) (hz : f.f (i+1) z = B.d i (i+1) y) :
    h.δ i (C.cls i x hx) = A.cls (i+1) z (h.cycle_of_lift i (i+1) y z hz) :=
  h.δ'_cls i (i+1) rfl x hx y hy z hz

variable {A' B' C' : CochainComplex (ModuleCat.{v} R) ℤ}
  {f' : A' ⟶ B'} {g' : B' ⟶ C'} (h' : IsSES f' g')
  (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
  (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)

include b hf hg

lemma δ_natural_apply (i : ℤ) (x : C.homology i) :
    h'.δ i (homologyMap c i x) = homologyMap a (i+1) (h.δ i x) :=
  ConcreteCategory.congr_hom (h.δ_natural h' a b c hf hg i) x

end IsSES
end CategoryTheory

end OAI.NumberTheory.BirchSwinnertonDyer
