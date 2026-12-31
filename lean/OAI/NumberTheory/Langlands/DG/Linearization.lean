module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Field.Rat

/-!
# Rational linearization of a small category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

structure Linearization (J : Type) where
  val : J

namespace Linearization

variable {J : Type} [Category.{0} J]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

abbrev H (x y : J) := (x ⟶ y) →₀ ℚ

variable {x y z w : J}

def gen (f : x ⟶ y) : H x y := Finsupp.single f 1

def lift (a : (x ⟶ y) → V) : H x y →ₗ[ℚ] V := Finsupp.lift _ _ _ a

lemma lift_gen (a : (x ⟶ y) → V) (f) : lift a (gen f) = a f := by
  simp [lift,gen]

lemma elim {P : H x y → Prop} (f)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (gen : ∀ g, P (gen g)) : P f :=
  Finsupp.induction_linear f zero add fun g r => by
    simpa [Linearization.gen, Finsupp.smul_single] using smul r _ (gen g)

def mul : H x y →ₗ[ℚ] H y z →ₗ[ℚ] H x z :=
  lift fun f => lift fun g => gen (f ≫ g)

lemma mul_gen (f : x ⟶ y) (g : y ⟶ z) : mul (gen f) (gen g) = gen (f ≫ g) := by
  rw [mul,lift_gen,lift_gen]

lemma id_mul (f : H x y) : mul (gen (𝟙 x)) f = f := by
  induction f using elim <;> simp [*,mul_gen]

lemma mul_id (f : H x y) : mul f (gen (𝟙 y)) = f := by
  induction f using elim <;> simp [*,mul_gen]

lemma assoc (f : H x y) (g : H y z) (h : H z w) :
    mul (mul f g) h = mul f (mul g h) := by
  induction f using elim
  case gen =>
    induction g using elim
    case gen =>
      induction h using elim
      case gen => simp [mul_gen]
      all_goals simp [*]
    all_goals simp [*]
  all_goals simp [*]

instance : Category (Linearization J) where
  Hom x y := H x.val y.val
  id _ := gen (𝟙 _)
  comp f g := mul f g
  id_comp := id_mul
  comp_id := mul_id
  assoc := assoc

instance : Preadditive (Linearization J) where
  homGroup x y := inferInstanceAs (AddCommGroup (H x.val y.val))
  add_comp _ _ _ f f' g := LinearMap.congr_fun (mul.map_add f f') g
  comp_add _ _ _ f _ _ := (mul f).map_add _ _

instance : Linear ℚ (Linearization J) where
  homModule x y := inferInstanceAs (Module ℚ (H x.val y.val))
  comp_smul _ _ _ f _ _ := (mul f).map_smul _ _
  smul_comp _ _ _ r f g := LinearMap.congr_fun (mul.map_smul r f) g

end Linearization
end OAI.NumberTheory.Langlands.DG
