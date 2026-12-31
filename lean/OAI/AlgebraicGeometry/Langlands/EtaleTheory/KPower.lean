module

public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.Algebra.CharP.Lemmas
import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-! # Absolute Frobenius -/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
## Absolute Frobenius in the space category
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space
variable {p : ℕ} {X Y : Space ℤ} {A B : CommAlgCat.{0} ℤ}

/-- All affine points have p = 0. -/
def InChar (p : ℕ) (X : Space ℤ) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} ℤ⦄ (_ : X A), (p : A) = 0

theorem InChar.pull (h : InChar p Y) (f : X ⟶ Y) : InChar p X :=
  fun _ x => h (f.app x)

theorem inChar_spec : InChar p (Spec A) ↔ (p : A) = 0 :=
  ⟨fun h => h (𝟙 _), fun h _ x => by rw [← map_natCast x.hom, h, map_zero]⟩

namespace InChar

variable [Fact p.Prime]

def ringPow {R : Type} [CommRing R] (h : (p : R) = 0) (n : ℕ) : R →+* R where
  toFun x := x ^ (p ^ n)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  map_add' x y := by
    cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim ..
    have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
    exact add_pow_expChar_pow x y p n

def algPow (h : (p : A) = 0) (n : ℕ) : A ⟶ A :=
  CommAlgCat.ofHom {(ringPow h n) with
    commutes' := fun z =>
      DFunLike.congr_fun (Subsingleton.elim ((ringPow h n).comp (algebraMap ℤ A))
        (algebraMap ℤ A)) z }

@[simp] theorem algPow_apply (h : (p : A) = 0) (n : ℕ) (x : A) :
    algPow h n x = x ^ (p ^ n) := rfl

/-- Absolute pⁿ-power endomorphism. -/
def power (h : InChar p X) (n : ℕ) : X ⟶ X where
  app x := X.map (algPow (h x) n) x
  naturality φ x := by
    rw [← X.map_comp, ← X.map_comp]
    congr 1
    ext a
    exact (map_pow φ.hom a (p ^ n)).symm

theorem natural (h : InChar p X) (k : InChar p Y) (f : X ⟶ Y) (n : ℕ) :
    h.power n ≫ f = f ≫ k.power n :=
  hom_ext fun _ x => f.naturality _ x

theorem power_spec (h : InChar p (Spec A)) (n : ℕ) :
    h.power n = Spec.map (algPow (inChar_spec.mp h) n) := by
  apply ext_spec
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem power_add (h : InChar p X) (n m : ℕ) :
    h.power (n+m) = h.power n ≫ h.power m := by
  refine hom_ext fun A x => ?_
  change X.map (algPow (h x) _) x = X.map (algPow (h x) _) (X.map (algPow (h x) _) x)
  rw [← X.map_comp]
  congr 1
  ext a
  simp [pow_add,pow_mul]

@[simp] theorem power_zero (h : InChar p X) : h.power 0 = 𝟙 X := by
  refine hom_ext fun A x => ?_
  change X.map (algPow (h x) _) x = x
  rw [show algPow (A := A) (h x) 0 = 𝟙 _ by ext; simp, X.map_id]

end InChar

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Absolute Frobenius on points
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG Space

theorem InChar.ptMap_power {p : ℕ} [Fact p.Prime] {X : Space ℤ} (h : InChar p X) (n : ℕ) :
    ptMap (h.power n) = id := by
  funext t
  induction t using Pt.inductionField with
  | point _ x =>
    change point (X.map (algPow (h x) n) x) _ = point x _
    rw [point_map]
    exact congrArg _ (Subsingleton.elim ..)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
