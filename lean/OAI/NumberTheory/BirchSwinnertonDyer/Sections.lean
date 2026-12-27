module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechZero
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Sections and Čech complexes

Basic API and long exact sequences for SES of chart diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open _root_.HomologicalComplex HomologicalComplex

variable {I T : Type*} [Finite I] [LinearOrder I] [Category* T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : Sh I T C}

def RΓmap (a : X ⟶ Y) : RΓ X ⟶ RΓ Y := (globalComplex T I).map a

def RΓiso (e : X ≅ Y) : RΓ X ≅ RΓ Y := (globalComplex T I).mapIso e

@[simp] theorem RΓmap_id : RΓmap (𝟙 X) = 𝟙 _ := (globalComplex T I).map_id _
@[simp] theorem RΓmap_comp (a : X ⟶ Y) (b : Y ⟶ Z) :
    RΓmap (a ≫ b) = RΓmap a ≫ RΓmap b := (globalComplex T I).map_comp _ _

@[simp] theorem RΓiso_hom (e : X ≅ Y) : (RΓiso e).hom = RΓmap e.hom := rfl
@[simp] theorem RΓiso_inv (e : X ≅ Y) : (RΓiso e).inv = RΓmap e.inv := rfl


instance (X : Sh I T C) (d : T) : ((RΓ X).obj d).IsStrictlyGE 0 :=
  (inferInstance : ((cech I).cochain (X.obj d)).IsStrictlyGE 0)

instance (X : Sh I T C) (d : T) : ((RΓ X).obj d).IsStrictlyLE (Nat.card I) :=
  (inferInstance : ((cech I).cochain (X.obj d)).IsStrictlyLE (Nat.card I))

theorem concentrated_iff {d : T} :
    Concentrated X d ↔ ((RΓ X).obj d).IsLE 0 :=
  ⟨And.right, fun h => ⟨inferInstance,h⟩⟩

theorem Concentrated.of_iso {d : T} (h : Concentrated X d) (e : X ≅ Y) :
    Concentrated Y d := by
  rw [concentrated_iff] at *
  exact CochainComplex.isLE_of_iso ((RΓiso e).app d) _

def ΓzeroIso (X : Sh I T C) : H0 (RΓ X) ≅ Γ X :=
  NatIso.ofComponents (fun d => Cech.zeroIso (X.obj d))
    (fun f => Cech.zeroIso_naturality (X.map f))

def Γzero (X : Sh I T C) (d : T) : ((RΓ X).obj d).homology 0 ≅ (Γ X).obj d :=
  (ΓzeroIso X).app d

@[reassoc] theorem Γzero_naturality (f : X ⟶ Y) (d : T) :
    homologyMap ((RΓmap f).app d) 0 ≫ (Γzero Y d).hom =
    (Γzero X d).hom ≫ (Γmap f).app d :=
  Cech.zeroIso_naturality (f.app d)

variable {d : T} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Kge_iff (K : CochainComplex C ℤ) (n : ℤ) :
    K.IsGE n ↔ ∀ i < n, IsZero (K.homology i) := by
  simp only [CochainComplex.isGE_iff, exactAt_iff_isZero_homology]

theorem Kle_iff (K : CochainComplex C ℤ) (n : ℤ) :
    K.IsLE n ↔ ∀ i > n, IsZero (K.homology i) := by
  simp only [CochainComplex.isLE_iff, exactAt_iff_isZero_homology]

theorem inZero_iff (K : CochainComplex C ℤ) :
    InZero K ↔ ∀ i, i ≠ 0 → IsZero (K.homology i) := by
  rw [InZero, Kge_iff, Kle_iff]
  exact ⟨fun h i hi => (lt_or_gt_of_ne hi).elim (h.1 i) (h.2 i),
    fun h => ⟨fun i hi => h i hi.ne, fun i hi => h i hi.ne'⟩⟩

theorem Concentrated.isZero (h : Concentrated X d) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((RΓ X).obj d).homology i) :=
  (inZero_iff _).mp h i hi

theorem Γ_zero_of_ge {n : ℤ} (h : ((RΓ X).obj d).IsGE n) (hn : 0 < n) :
    IsZero ((Γ X).obj d) :=
  (Γzero X d).isZero_iff.mp ((Kge_iff _ _).mp h _ hn)

theorem Γ_zero_iff : IsZero ((Γ X).obj d) ↔ ((RΓ X).obj d).IsGE 1 := by
  constructor
  · intro h
    apply (Kge_iff _ _).mpr
    intro i hi
    by_cases hi : i = 0
    · subst i
      exact (Γzero X d).isZero_iff.mpr h
    exact (Kge_iff _ 0).mp inferInstance i (by omega)
  · exact fun h => Γ_zero_of_ge h (by decide)

instance : PreservesFiniteLimits (globalComplex (C := C) T I) := by
  constructor
  intro J _ _
  unfold globalComplex
  infer_instance
instance : PreservesFiniteColimits (globalComplex (C := C) T I) := by
  constructor
  intro J _ _
  unfold globalComplex
  infer_instance

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair.mapRΓ (h : ExactPair f g) :
    ExactPair (RΓmap f) (RΓmap g) :=
  h.map (globalComplex T I)

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.mapRΓ (h : IsSES f g) :
    IsSES (RΓmap f) (RΓmap g) :=
  h.map (globalComplex T I)

variable (d) in
def δΓ (h : IsSES f g) : (Γ Z).obj d ⟶ ((RΓ X).obj d).homology 1 :=
  (Γzero Z d).inv ≫ (h.mapRΓ.app d).δ 0

end BSD.P2

namespace CategoryTheory.IsSES
open BSD.P2 _root_.HomologicalComplex HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts
variable {I T : Type*} [Finite I] [LinearOrder I] [Category* T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : Sh I T C}

variable {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) (d : T)
include h

theorem exact_Γ : ExactPair ((Γmap f).app d) ((Γmap g).app d) :=
  ((h.mapRΓ.app d).exact₂ 0).of_iso (Γzero X d) (Γzero Y d) (Γzero Z d)
    (Γzero_naturality f d).symm (Γzero_naturality g d).symm

theorem exact_Γδ : ExactPair ((Γmap g).app d) (δΓ d h) := by
  refine ((h.mapRΓ.app d).exact₃' 0 1 rfl).of_iso
    (Γzero Y d) (Γzero Z d) (Iso.refl _) (Γzero_naturality g d).symm ?_
  rw [δΓ, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
  rfl

theorem exact_δΓ : ExactPair (δΓ d h) (homologyMap ((RΓmap f).app d) 1) :=
  (exactPair_epi_comp_iff ..).mpr ((h.mapRΓ.app d).exact₁' 0 1 rfl)

variable {d}

theorem ses_Γ_of_one (hX : IsZero (((RΓ X).obj d).homology 1)) :
    IsSES ((Γmap f).app d) ((Γmap g).app d) := by
  have := h.mono
  exact ⟨h.exact_Γ d, inferInstance, (h.exact_Γδ d).epi_iff.mpr (hX.eq_of_tgt _ _)⟩

theorem ses_Γ (hX : Concentrated X d) :
    IsSES ((Γmap f).app d) ((Γmap g).app d) :=
  h.ses_Γ_of_one (hX.isZero _ one_ne_zero)


theorem conc_right (hX : Concentrated X d) (hY : Concentrated Y d) :
    Concentrated Z d := by
  rw [concentrated_iff, Kle_iff]
  intro i hi
  exact ((h.mapRΓ.app d).exact₃ i).isZero (hY.isZero _ hi.ne')
    (hX.isZero _ (by omega))

theorem conc_mid (hX : Concentrated X d) (hZ : Concentrated Z d) :
    Concentrated Y d := by
  rw [concentrated_iff, Kle_iff]
  intro i hi
  exact ((h.mapRΓ.app d).exact₂ i).isZero (hX.isZero _ hi.ne') (hZ.isZero _ hi.ne')

theorem conc_left (hY : Concentrated Y d) (hZ : Concentrated Z d)
    (he : Epi ((Γmap g).app d)) : Concentrated X d := by
  rw [concentrated_iff, Kle_iff]
  intro i hi
  by_cases hi' : i = 1
  · subst i
    apply (h.exact_δΓ d).isZero_iff.mpr
    exact ⟨(h.exact_Γδ d).epi_iff.mp he,(hY.isZero _ hi.ne').eq_of_tgt _ _⟩
  exact ((h.mapRΓ.app d).exact₁' (i-1) i (by omega)).isZero
    (hZ.isZero _ (by omega)) (hY.isZero _ hi.ne')

theorem mono_Γ_right (hX : IsZero ((Γ X).obj d)) : Mono ((Γmap g).app d) :=
  (h.exact_Γ d).mono_iff.mpr (hX.eq_of_src _ _)

end CategoryTheory.IsSES
namespace BSD.P2
open SharedCat _root_.HomologicalComplex HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I T : Type*} [Finite I] [LinearOrder I] [Category* T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {X Y Z : Sh I T C}


variable (F : C ⥤ D)

abbrev cpost [F.PreservesZeroMorphisms] (R : ChDiagram T C) : ChDiagram T D :=
  R ⋙ F.mapHomologicalComplex _

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def cohomPost (R : ChDiagram T C) (i : ℤ) :
    cohom (cpost F R) i ≅ cohom R i ⋙ F :=
  NatIso.ofComponents (fun d => mapHomologyIso (R.obj d) F i)
    (fun a => mapHomologyIso_hom_naturality F i (R.map a))

def Sh.RΓpush (X : Sh I T C) : cpost F (RΓ X) ≅ RΓ ((Sh.push F).obj X) :=
  letI := Functor.additive_of_preserves_binary_products F
  NatIso.ofComponents (fun d => (cech I).cochainIso F (X.obj d))
    (fun f => (cech I).cochainComparison_naturality F (X.map f))

def cohomIso {R S : ChDiagram T C} (e : R ≅ S) (i : ℤ) :
    cohom R i ≅ cohom S i :=
  Functor.isoWhiskerRight e (homologyFunctor _ _ i)

def Sh.cohomPush (X : Sh I T C) (i : ℤ) :
    cohom (RΓ X) i ⋙ F ≅ cohom (RΓ ((push F).obj X)) i :=
  (cohomPost F (RΓ X) i).symm ≪≫ cohomIso (RΓpush F X) i

theorem Concentrated.push {d : T} (h : Concentrated X d) :
    Concentrated ((Sh.push F).obj X) d :=
  (inZero_iff _).mpr (fun i hi =>
    ((Sh.cohomPush F X i).app d).isZero_iff.mp (F.map_isZero (h.isZero i hi)))

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
