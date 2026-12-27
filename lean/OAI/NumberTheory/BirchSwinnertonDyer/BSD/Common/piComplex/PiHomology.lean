module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Cohomology of a product of complexes

Concrete products, including infinite products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex

universe u v
variable {R : Type v} [Ring R] {I : Type u}
  {X Y Z : I → CochainComplex (ModuleCat.{u} R) ℤ}
  {A B : CochainComplex (ModuleCat.{u} R) ℤ}

lemma lift_map (f : ∀ i, A ⟶ X i) (g : ∀ i, X i ⟶ Y i) :
    lift f ≫ map g = lift (fun i ↦ f i ≫ g i) := rfl

lemma comp_lift (f : A ⟶ B) (g : ∀ i, B ⟶ X i) :
    f ≫ lift g = lift (fun i ↦ f ≫ g i) := rfl

@[simp] lemma lift_zero : lift (fun i ↦ (0 : A ⟶ X i)) = 0 := rfl

lemma lift_add (f g : ∀ i, A ⟶ X i) :
    lift (fun i ↦ f i + g i) = lift f + lift g := rfl

@[simp] lemma map_id : map (fun i ↦ 𝟙 (X i)) = 𝟙 _ := rfl

@[simp] lemma map_zero : map (fun i ↦ (0 : X i ⟶ Y i)) = 0 := rfl

lemma map_add (f g : ∀ i, X i ⟶ Y i) :
    map (fun i ↦ f i + g i) = map f + map g := rfl

lemma map_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    map (fun i ↦ f i ≫ g i) = map f ≫ map g := rfl

lemma ι_map (f : ∀ i, X i ⟶ Y i) (i : I) :
    ι X i ≫ map f = f i ≫ ι Y i := by
  apply hom_ext
  intro j
  by_cases h : i = j
  · subst j; simp
  · simp [ι_π_ne, h]

/-- Product of isomorphisms. -/
def iso (e : ∀ i, X i ≅ Y i) : piComplex X ≅ piComplex Y where
  hom := map (fun i ↦ (e i).hom)
  inv := map (fun i ↦ (e i).inv)
  hom_inv_id := by simp [← map_comp]
  inv_hom_id := by simp [← map_comp]

@[simp] lemma iso_hom (e : ∀ i, X i ≅ Y i) :
    (iso e).hom = map (fun i ↦ (e i).hom) := rfl

@[simp] lemma iso_inv (e : ∀ i, X i ≅ Y i) :
    (iso e).inv = map (fun i ↦ (e i).inv) := rfl

lemma map_isIso (f : ∀ i, X i ⟶ Y i) (h : ∀ i, IsIso (f i)) : IsIso (map f) :=
  (iso fun i ↦ asIso (f i)).isIso_hom

section
variable (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)

lemma map_exactPair (h : ∀ i, ExactPair (f i) (g i)) :
    ExactPair (map f) (map g) := by
  refine .of_f fun n ↦ .of_module fun y ↦ ?_
  constructor
  · intro hy
    choose x hx using fun i ↦ (((h i).f n).ex (y i)).mp (congrFun hy i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun i ↦ ((h i).f n).ex.apply_apply_eq_zero (x i)

lemma map_isSES (h : ∀ i, IsSES (f i) (g i)) :
    IsSES (map f) (map g) :=
  .of_f fun n ↦ .of_module
    (Function.Injective.piMap (fun i ↦ ((h i).f n).inj))
    ((map_exactPair f g (fun i ↦ (h i).toExactPair)).f n).ex
    (Function.Surjective.piMap (fun i ↦ ((h i).f n).surj))

end

open _root_.CochainComplex CochainComplex

lemma homology_ext (n : ℤ) {a b : (piComplex X).homology n}
    (h : ∀ i, homologyMap (π X i) n a = homologyMap (π X i) n b) : a = b := by
  obtain ⟨x, hx, rfl⟩ := (piComplex X).exists_cls n a
  obtain ⟨y, hy, rfl⟩ := (piComplex X).exists_cls n b
  rw [cls_eq_iff]
  simp only [homologyMap_cls, cls_eq_iff] at h
  choose z hz using h
  exact ⟨z, funext hz⟩

/-- Cohomology of a product. -/
def homologyEquiv (X : I → CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    (piComplex X).homology n ≃ₗ[R] (∀ i, (X i).homology n) :=
  LinearEquiv.ofBijective (LinearMap.pi (fun i ↦ (homologyMap (π X i) n).hom)) <| by
    refine ⟨fun _ _ h ↦ homology_ext n (congrFun h), fun a ↦ ?_⟩
    choose x hx ha using fun i ↦ (X i).exists_cls n (a i)
    refine ⟨(piComplex X).cls n x (funext hx), funext fun i ↦ ?_⟩
    exact (homologyMap_cls (π X i) n x _).trans (ha i)

@[simp] lemma homologyEquiv_apply (n : ℤ) (a : (piComplex X).homology n) (i : I) :
    homologyEquiv X n a i = homologyMap (π X i) n a := rfl

@[simp] lemma homologyEquiv_symm_π (n : ℤ) (a : ∀ i, (X i).homology n) (i : I) :
    homologyMap (π X i) n ((homologyEquiv X n).symm a) = a i := by
  rw [← homologyEquiv_apply, LinearEquiv.apply_symm_apply]

@[simp] lemma homology_lift_π (f : ∀ i, A ⟶ X i) (n : ℤ)
    (a : A.homology n) (i : I) :
    homologyMap (π X i) n (homologyMap (lift f) n a) =
    homologyMap (f i) n a := by
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, lift_π]

@[simp] lemma homology_map_π (f : ∀ i, X i ⟶ Y i) (n : ℤ)
    (a : (piComplex X).homology n) (i : I) :
    homologyMap (π Y i) n (homologyMap (map f) n a) =
    homologyMap (f i) n (homologyMap (π X i) n a) :=
  ConcreteCategory.congr_hom (homologyMap_square (map_π f i) n) a

lemma map_quasiIsoAt (f : ∀ i, X i ⟶ Y i) (n : ℤ) (h : ∀ i, QuasiIsoAt (f i) n) :
    QuasiIsoAt (map f) n := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have he : ⇑(ConcreteCategory.hom (homologyMap (map f) n)) =
      (homologyEquiv Y n).symm ∘ (Pi.map fun i ↦ homologyMap (f i) n) ∘ homologyEquiv X n := by
    ext a
    refine homology_ext n (fun i ↦ ?_)
    simp
  rw [he]
  exact (homologyEquiv Y n).symm.bijective.comp
    ((Function.Bijective.piMap (fun _ ↦ ConcreteCategory.bijective_of_isIso _)).comp
      (homologyEquiv X n).bijective)

lemma map_quasiIso (f : ∀ i, X i ⟶ Y i) (h : ∀ i, QuasiIso (f i)) :
    QuasiIso (map f) :=
  ⟨fun n ↦ map_quasiIsoAt f n (by infer_instance)⟩

variable (X)

lemma finite_homology (n : ℤ) [Finite I] [∀ i, Finite ((X i).homology n)] :
    Finite ((piComplex X).homology n) :=
  Finite.of_equiv _ (homologyEquiv X n).symm.toEquiv

open Limits

/-- The fan on cohomology of a product. -/
abbrev homologyFan (n : ℤ) : Fan (fun i ↦ (X i).homology n) :=
  Fan.mk _ fun i ↦ homologyMap (π X i) n

/-- Cohomology preserves the product. -/
def homologyIsLimit (n : ℤ) : IsLimit (homologyFan X n) := by
  let l (s : Fan (fun i ↦ (X i).homology n)) :
      s.pt ⟶ (piComplex X).homology n :=
    ModuleCat.ofHom ((homologyEquiv X n).symm.toLinearMap.comp
      (LinearMap.pi fun i ↦ (s.proj i).hom))
  have fac (s) (i) : l s ≫ homologyMap (π X i) n = s.proj i := by
    ext
    exact homologyEquiv_symm_π n _ i
  refine Fan.IsLimit.mk _ l fac (fun s m hm ↦ ?_)
  ext x
  exact homology_ext n fun i ↦
    ConcreteCategory.congr_hom ((hm i).trans (fac s i).symm) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex
