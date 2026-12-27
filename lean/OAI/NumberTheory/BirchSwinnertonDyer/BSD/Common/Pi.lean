module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Concrete products of complexes of modules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

universe u v
variable {R : Type v} [Ring R] {I : Type u}

abbrev piComplex (X : I → CochainComplex (ModuleCat.{u} R) ℤ) : CochainComplex (ModuleCat.{u} R) ℤ where
  X n := ModuleCat.of R ((i : I) → (X i).X n)
  d n m := ModuleCat.ofHom (LinearMap.pi (fun i => ((X i).d n m).hom.comp (LinearMap.proj i)))
  shape n m h := by ext x i; simp [(X i).shape n m h]; rfl
  d_comp_d' n m k _ _ := by
    ext x i
    exact ConcreteCategory.congr_hom ((X i).d_comp_d n m k) (x i)

namespace piComplex
variable {X Y : I → CochainComplex (ModuleCat.{u} R) ℤ} {Z : CochainComplex (ModuleCat.{u} R) ℤ}

lemma d_apply (n m : ℤ) (x) (i) :
    ((piComplex X).d n m) x i = (X i).d n m (x i) := rfl

def π (X : I → CochainComplex (ModuleCat.{u} R) ℤ) (i : I) : piComplex X ⟶ X i where
  f _ := ModuleCat.ofHom (LinearMap.proj i)
  comm' _ _ _ := rfl

lemma π_apply (i : I) (n) (x) : (π X i).f n x = x i := rfl

def lift (f : ∀ i, Z ⟶ X i) : Z ⟶ piComplex X where
  f n := ModuleCat.ofHom (LinearMap.pi (fun i => ((f i).f n).hom))
  comm' n m _ := by
    ext z i
    exact ConcreteCategory.congr_hom ((f i).comm n m) z

lemma lift_apply (f : ∀ i, Z ⟶ X i) (n) (x) (i) :
    (lift f).f n x i = (f i).f n x := rfl

@[reassoc (attr := simp)]
lemma lift_π (f : ∀ i, Z ⟶ X i) (i) : lift f ≫ π X i = f i := rfl

lemma hom_ext {f g : Z ⟶ piComplex X}
    (h : ∀ i, f ≫ π X i = g ≫ π X i) : f = g := by
  ext n z i
  exact ConcreteCategory.congr_hom (congrArg (fun k => k.f n) (h i)) z

def map (f : ∀ i, X i ⟶ Y i) : piComplex X ⟶ piComplex Y :=
  lift (fun i => π _ i ≫ f i)

lemma map_apply (f : ∀ i, X i ⟶ Y i) (n) (x) (i) :
    (map f).f n x i = (f i).f n (x i) := rfl

@[reassoc (attr := simp)]
lemma map_π (f : ∀ i, X i ⟶ Y i) (i) : map f ≫ π Y i = π X i ≫ f i := rfl

open Limits

variable (X)

abbrev fan : Fan X := Fan.mk _ (π X)

def isLimit : IsLimit (fan X) :=
  Fan.IsLimit.mk _ (fun s => lift s.proj) (fun _ _ => rfl) (fun _ _ h => hom_ext h)

open scoped Classical in
def ι (i : I) : X i ⟶ piComplex X :=
  lift (fun j => if h : i = j then eqToHom (congrArg X h) else 0)

@[reassoc (attr := simp)]
lemma ι_π (i) : ι X i ≫ π X i = 𝟙 _ := by simp [ι]

@[reassoc (attr := simp)]
lemma ι_π_ne {i j} (h : i ≠ j) : ι X i ≫ π X j = 0 := by simp [ι, h]

lemma ι_apply (i) (n) (x) : (ι X i).f n x i = x :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f n) (ι_π X i)) x

lemma ι_apply_ne {i j} (h : i ≠ j) (n) (x) : (ι X i).f n x j = 0 :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f n) (ι_π_ne X h)) x

end piComplex
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
