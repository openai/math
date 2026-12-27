module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Realization at places (uniform API)
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]

attribute [local irreducible] Adic.Hat Frac.functor

variable (v : Place ℚ)

namespace QForm

variable (P) in
/-- The realization at the place `v`, valued in abelian sheaves. -/
@[instance_reducible]
def realizeFunctor : QForm P ⥤ P.RAb :=
  match v with
  | .infinite _ => archFunctor P
  | .finite p => adicFunctor P p

variable (P)

lemma realizeFunctor_infinite (w : IPlace ℚ) :
    realizeFunctor P (.infinite w) = archFunctor P := rfl

lemma realizeFunctor_finite (p : Nat.Primes) :
    realizeFunctor P (.finite p) = adicFunctor P p := rfl

instance : PreservesFiniteLimits (realizeFunctor P v) := by
  cases v with
  | infinite w => rw [realizeFunctor_infinite]; infer_instance
  | finite p => rw [realizeFunctor_finite]; infer_instance

instance : PreservesFiniteColimits (realizeFunctor P v) := by
  cases v with
  | infinite w => rw [realizeFunctor_infinite]; infer_instance
  | finite p => rw [realizeFunctor_finite]; infer_instance

instance : (realizeFunctor P v).Additive :=
  Functor.additive_of_preserves_binary_products _

variable {P} {X Y Z : QForm P}

@[instance_reducible]
def realize (X : QForm P) := (realizeFunctor P v).obj X

def realizeMap (f : X ⟶ Y) : X.realize v ⟶ Y.realize v :=
  (realizeFunctor P v).map f

@[simp] theorem realizeFunctor_obj : (realizeFunctor P v).obj X = (X.realize v) := rfl

@[simp] theorem realizeFunctor_map (f : X ⟶ Y) : (realizeFunctor P v).map f = realizeMap v f := rfl

@[simp] theorem realizeMap_id :
    realizeMap v (𝟙 X) = 𝟙 (X.realize v) :=
  (realizeFunctor P v).map_id ..

@[simp] theorem realizeMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    realizeMap v (f ≫ g) = realizeMap v f ≫ realizeMap v g :=
  (realizeFunctor P v).map_comp ..

@[simp] theorem realizeMap_zero :
    realizeMap v (0 : X ⟶ Y) = 0 :=
  (realizeFunctor P v).map_zero ..

@[simp] theorem realizeMap_add (f g : X ⟶ Y) :
    realizeMap v (f + g) = realizeMap v f + realizeMap v g :=
  (realizeFunctor P v).map_add ..

@[simp] theorem realizeMap_neg (f : X ⟶ Y) :
    realizeMap v (-f) = -realizeMap v f :=
  (realizeFunctor P v).map_neg ..

@[simp] theorem realizeMap_sub (f g : X ⟶ Y) :
    realizeMap v (f - g) = realizeMap v f - realizeMap v g :=
  (realizeFunctor P v).map_sub ..

@[simp] theorem realizeMap_nsmul (f : X ⟶ Y) (n : ℕ) :
    realizeMap v (n • f) = n • realizeMap v f :=
  (realizeFunctor P v).map_nsmul ..

@[simp] theorem realizeMap_zsmul (f : X ⟶ Y) (n : ℤ) :
    realizeMap v (n • f) = n • realizeMap v f :=
  (realizeFunctor P v).map_zsmul ..

@[simp] theorem realizeMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    realizeMap v (∑ i ∈ s, f i) = ∑ i ∈ s, realizeMap v (f i) :=
  (realizeFunctor P v).map_sum ..

instance (f : X ⟶ Y) [Mono f] : Mono (realizeMap v f) :=
  inferInstanceAs (Mono ((realizeFunctor P v).map f))

instance (f : X ⟶ Y) [Epi f] : Epi (realizeMap v f) :=
  inferInstanceAs (Epi ((realizeFunctor P v).map f))

instance (f : X ⟶ Y) [IsIso f] : IsIso (realizeMap v f) :=
  inferInstanceAs (IsIso ((realizeFunctor P v).map f))

@[simp] theorem realizeMap_inv (f : X ⟶ Y) [IsIso f] :
    realizeMap v (inv f) = inv (realizeMap v f) :=
  (realizeFunctor P v).map_inv ..

def realizeIso (e : X ≅ Y) : (X.realize v) ≅ (Y.realize v) :=
  (realizeFunctor P v).mapIso e

@[simp] theorem realizeIso_hom (e : X ≅ Y) :
    (realizeIso v e).hom = realizeMap v e.hom := rfl

@[simp] theorem realizeIso_inv (e : X ≅ Y) :
    (realizeIso v e).inv = realizeMap v e.inv := rfl


def toRealize (X : QForm P) : X.generic ⟶ X.realize v :=
  match v with
  | .infinite _ => X.toArch
  | .finite p => X.toAdic p

@[simp] lemma realize_infinite (w : IPlace ℚ) :
    X.realize (.infinite w) = X.arch := rfl

@[simp] lemma realize_finite (p : Nat.Primes) :
    X.realize (.finite p) = X.adic p := rfl

@[simp] lemma realizeMap_infinite (w : IPlace ℚ) (f : X ⟶ Y) :
    realizeMap (.infinite w) f = archMap f := rfl

@[simp] lemma realizeMap_finite (p : Nat.Primes) (f : X ⟶ Y) :
    realizeMap (.finite p) f = adicMap p f := rfl

@[simp] lemma toRealize_infinite (w : IPlace ℚ) :
    X.toRealize (.infinite w) = X.toArch := rfl

@[simp] lemma toRealize_finite (p : Nat.Primes) :
    X.toRealize (.finite p) = X.toAdic p := rfl

@[reassoc] lemma toRealize_naturality (f : X ⟶ Y) :
    genericMap f ≫ Y.toRealize v = X.toRealize v ≫ realizeMap v f := by
  cases v with
  | infinite w => exact toArch_naturality f
  | finite p => exact toAdic_naturality p f

lemma realizeMap_injective [Mono (Y.toRealize v)] {f g : X ⟶ Y}
    (h : realizeMap v f = realizeMap v g) : f = g := by
  apply genericMap_injective
  rw [← cancel_mono (Y.toRealize v), toRealize_naturality, toRealize_naturality, h]

lemma mono_of_mono_realize [Mono (X.toRealize v)] (f : X ⟶ Y)
    [Mono (realizeMap v f)] : Mono f where
  right_cancellation g₁ g₂ h := by
    apply realizeMap_injective v
    rw [← cancel_mono (realizeMap v f), ← realizeMap_comp, ← realizeMap_comp, h]

end QForm

namespace Lat

variable {X Y Z : Lat P}

@[instance_reducible]
def realize (X : Lat P) := X.toQ.realize v

@[simp] lemma realize_toQ : X.toQ.realize v = X.realize v := rfl

def Hom.realize (f : X ⟶ Y) : X.realize v ⟶ Y.realize v :=
  match v with
  | .infinite _ => f.arch.hom
  | .finite p => f.adic p

@[simp] lemma realizeMap_toQ (f : X ⟶ Y) :
    QForm.realizeMap v f.toQ = f.realize v := by
  cases v with
  | infinite _ => exact archMap_toQ f
  | finite p => exact adicMap_toQ p f

variable (P) in
@[instance_reducible]
def realizeFunctor : Lat P ⥤ P.RAb where
  obj := realize v
  map := Hom.realize v
  map_id _ := by rw [← realizeMap_toQ, id_toQ, QForm.realizeMap_id]; rfl
  map_comp _ _ := by simp only [← realizeMap_toQ, comp_toQ, QForm.realizeMap_comp]

instance : (realizeFunctor P v).Additive where
  map_add {X Y f g} := by
    change (f + g).realize v = f.realize v + g.realize v
    simp only [← realizeMap_toQ, add_toQ, QForm.realizeMap_add]

@[simp] theorem realizeFunctor_obj : (realizeFunctor P v).obj X = (X.realize v) := rfl

@[simp] theorem realizeFunctor_map (f : X ⟶ Y) : (realizeFunctor P v).map f = Hom.realize v f := rfl

@[simp] theorem id_realize :
    Hom.realize v (𝟙 X) = 𝟙 (X.realize v) :=
  (realizeFunctor P v).map_id ..

@[simp] theorem comp_realize (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hom.realize v (f ≫ g) = Hom.realize v f ≫ Hom.realize v g :=
  (realizeFunctor P v).map_comp ..

@[simp] theorem zero_realize :
    Hom.realize v (0 : X ⟶ Y) = 0 :=
  (realizeFunctor P v).map_zero ..

@[simp] theorem add_realize (f g : X ⟶ Y) :
    Hom.realize v (f + g) = Hom.realize v f + Hom.realize v g :=
  (realizeFunctor P v).map_add ..

@[simp] theorem neg_realize (f : X ⟶ Y) :
    Hom.realize v (-f) = -Hom.realize v f :=
  (realizeFunctor P v).map_neg ..

@[simp] theorem sub_realize (f g : X ⟶ Y) :
    Hom.realize v (f - g) = Hom.realize v f - Hom.realize v g :=
  (realizeFunctor P v).map_sub ..

@[simp] theorem nsmul_realize (f : X ⟶ Y) (n : ℕ) :
    Hom.realize v (n • f) = n • Hom.realize v f :=
  (realizeFunctor P v).map_nsmul ..

@[simp] theorem zsmul_realize (f : X ⟶ Y) (n : ℤ) :
    Hom.realize v (n • f) = n • Hom.realize v f :=
  (realizeFunctor P v).map_zsmul ..

@[simp] theorem sum_realize {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    Hom.realize v (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.realize v (f i) :=
  (realizeFunctor P v).map_sum ..

instance (f : X ⟶ Y) [IsIso f] : IsIso (Hom.realize v f) :=
  inferInstanceAs (IsIso ((realizeFunctor P v).map f))

@[simp] theorem inv_realize (f : X ⟶ Y) [IsIso f] :
    Hom.realize v (inv f) = inv (Hom.realize v f) :=
  (realizeFunctor P v).map_inv ..

def realizeIso (e : X ≅ Y) : (X.realize v) ≅ (Y.realize v) :=
  (realizeFunctor P v).mapIso e

@[simp] theorem realizeIso_hom (e : X ≅ Y) :
    (realizeIso v e).hom = Hom.realize v e.hom := rfl

@[simp] theorem realizeIso_inv (e : X ≅ Y) :
    (realizeIso v e).inv = Hom.realize v e.inv := rfl


def toRealize (X : Lat P) : X.generic ⟶ X.realize v := X.toQ.toRealize v

@[simp] lemma toRealize_toQ : X.toQ.toRealize v = X.toRealize v := rfl

@[simp] lemma realize_infinite (w : IPlace ℚ) :
    X.realize (.infinite w) = X.arch.obj := rfl

@[simp] lemma realize_finite (p : Nat.Primes) :
    X.realize (.finite p) = X.adic p := rfl

@[simp] lemma Hom.realize_infinite (w : IPlace ℚ) (f : X ⟶ Y) :
    f.realize (.infinite w) = f.arch.hom := rfl

@[simp] lemma Hom.realize_finite (p : Nat.Primes) (f : X ⟶ Y) :
    f.realize (.finite p) = f.adic p := rfl

@[simp] lemma toRealize_infinite (w : IPlace ℚ) :
    X.toRealize (.infinite w) = X.toArch := rfl

@[simp] lemma toRealize_finite (p : Nat.Primes) :
    X.toRealize (.finite p) = X.toAdic p := rfl

@[reassoc] lemma toRealize_naturality (f : X ⟶ Y) :
    f.generic ≫ Y.toRealize v = X.toRealize v ≫ f.realize v := by
  rw [← realizeMap_toQ]
  exact QForm.toRealize_naturality v f.toQ

instance : Mono (X.toRealize v) := by
  cases v with
  | infinite _ => exact inferInstanceAs (Mono X.toArch)
  | finite p => exact inferInstanceAs (Mono (X.toAdic p))

instance : Mono (X.toQ.toRealize v) := inferInstanceAs (Mono (X.toRealize v))

lemma realize_injective : Function.Injective (fun f : X ⟶ Y => f.realize v) := by
  intro f g h
  apply toQ_injective
  exact QForm.realizeMap_injective v (by rwa [realizeMap_toQ, realizeMap_toQ])

instance : (realizeFunctor P v).Faithful where
  map_injective h := realize_injective v h

lemma mono_realize_iff (f : X ⟶ Y) : Mono (f.realize v) ↔ Mono f.toQ := by
  rw [← realizeMap_toQ]
  exact ⟨fun _ => QForm.mono_of_mono_realize v _, fun _ => inferInstance⟩

lemma mono_adic_iff (p : Nat.Primes) (f : X ⟶ Y) : Mono (f.adic p) ↔ Mono f.toQ :=
  mono_realize_iff (.finite p) f

lemma mono_arch_hom_iff (f : X ⟶ Y) : Mono f.arch.hom ↔ Mono f.toQ :=
  mono_realize_iff (.infinite ratInf) f

variable (P) in
lemma toQFunctor_comp_realize :
    toQFunctor P ⋙ QForm.realizeFunctor P v = realizeFunctor P v :=
  CategoryTheory.Functor.ext (by intro; rfl) (by
    intro X Y f
    change QForm.realizeMap v f.toQ = 𝟙 (X.realize v) ≫ f.realize v ≫ 𝟙 (Y.realize v)
    rw [realizeMap_toQ, Category.id_comp, Category.comp_id])

variable (P) in
lemma realizeFunctor_infinite (w : IPlace ℚ) :
    realizeFunctor P (.infinite w) = archFunctor P ⋙ Ban.forget ℝ P := rfl

variable (P) in
lemma realizeFunctor_finite (p : Nat.Primes) :
    realizeFunctor P (.finite p) = adicFunctor P p := rfl

end Lat

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
