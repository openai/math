module
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Blades: the exterior algebra of complex-valued covectors

The input is a real vector space, e.g. a tangent space to a manifold.
We work in the **total** algebra so we can add forms of different degrees.

* `Cov E`: complex-valued real-linear covectors
* `Blade E`: their exterior algebra over ℂ (universal property among
  algebras in `Type`; also equipped with contraction)
* basic operations in namespace `Blade`
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

variable (E : Type) [AddCommGroup E] [Module ℝ E]

/-- Covectors. -/
abbrev Cov := E →ₗ[ℝ] ℂ

/-- Dual of the space of covectors. -/
abbrev CVec := Cov E →ₗ[ℂ] ℂ

structure BladePackage where
  B : Type
  [ring : Ring B]
  [alg : Algebra ℂ B]
  of : Cov E →ₗ[ℂ] B
  sq (l) : of l * of l = 0
  ind (P : B → Prop) (c : ∀ z : ℂ, P (algebraMap ℂ B z))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ l a, P a → P (of l * a)) (a) : P a
  lift {A : Type} [Ring A] [Algebra ℂ A] (f : Cov E →ₗ[ℂ] A) (h : ∀ l, f l * f l = 0) :
    ∃ g : B →ₐ[ℂ] A, ∀ l, g (of l) = f l
  inner : CVec E →ₗ[ℂ] B →ₗ[ℂ] B
  inner_one (u) : inner u 1 = 0
  inner_mul (u : CVec E) (l) (b) : inner u (of l * b) = u l • b - of l * inner u b

opaque rawBlade : BladePackage E := {
  B := ExteriorAlgebra ℂ (Cov E)
  of := ExteriorAlgebra.ι ℂ
  sq := ExteriorAlgebra.ι_sq_zero
  ind _ c a m x := CliffordAlgebra.left_induction _ c a (fun b l => m l b) x
  lift f h := ⟨_, ExteriorAlgebra.lift_ι_apply ℂ f h⟩
  inner := CliffordAlgebra.contractLeft
  inner_one := CliffordAlgebra.contractLeft_one _
  inner_mul := CliffordAlgebra.contractLeft_ι_mul
}

/-- The total exterior algebra over ℂ of complex-valued covectors. -/
@[expose] def Blade : Type := (rawBlade E).B

namespace Blade

instance : Ring (Blade E) := (rawBlade E).ring
instance : Algebra ℂ (Blade E) := (rawBlade E).alg

variable {E} {F : Type} [AddCommGroup F] [Module ℝ F] {G : Type} [AddCommGroup G] [Module ℝ G]

/-- Generator. -/
def of : Cov E →ₗ[ℂ] Blade E := (rawBlade E).of

@[simp] lemma of_sq (l : Cov E) : of l * of l = 0 := (rawBlade E).sq l

lemma of_swap (l k : Cov E) : of l * of k = -(of k * of l) := by
  have h := of_sq (l+k)
  rw [map_add, add_mul, mul_add, mul_add, of_sq, of_sq, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Induct using the generators, multiplying from the left. -/
@[elab_as_elim]
lemma induction {P : Blade E → Prop}
    (scalar : ∀ z : ℂ, P (z • 1))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ (l : Cov E) a, P a → P (of l * a))
    (a) : P a :=
  (rawBlade E).ind P (fun z => show P (algebraMap ℂ (Blade E) z) from
    by rw [Algebra.algebraMap_eq_smul_one]; exact scalar z) add mul a

section

variable {A : Type} [Ring A] [Algebra ℂ A]

/-- Universal property: extending a linear map on generators. -/
def lift (f : Cov E →ₗ[ℂ] A) (sq : ∀ l, f l * f l = 0) : Blade E →ₐ[ℂ] A :=
  ((rawBlade E).lift f sq).choose

@[simp] lemma lift_of (f : Cov E →ₗ[ℂ] A) (sq) (l) : lift f sq (of l) = f l :=
  ((rawBlade E).lift f sq).choose_spec l

lemma hom_ext {f g : Blade E →ₐ[ℂ] A} (h : ∀ l, f (of l) = g (of l)) : f = g := by
  ext a
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => simp [h,p]

end

/-- Scalar component. -/
def scalar : Blade E →ₐ[ℂ] ℂ := lift 0 (by simp)

@[simp] lemma scalar_of (l : Cov E) : scalar (of l) = 0 := lift_of 0 _ _

instance : Nontrivial (Blade E) :=
  ⟨0,1,fun h => (zero_ne_one : (0:ℂ) ≠ 1) (by simpa using congrArg (fun x : Blade E => scalar x) h)⟩

/-- Action of a linear map on covectors. -/
def map (f : Cov E →ₗ[ℂ] Cov F) : Blade E →ₐ[ℂ] Blade F :=
  lift (of.comp f) (fun _ => of_sq _)

@[simp] lemma map_of (f : Cov E →ₗ[ℂ] Cov F) (l) : map f (of l) = of (f l) :=
  lift_of (of.comp f) _ _

@[simp] lemma map_id (a : Blade E) : map .id a = a := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => simp [p]

lemma map_map (f : Cov F →ₗ[ℂ] Cov G) (g : Cov E →ₗ[ℂ] Cov F) (a) :
    map f (map g a) = map (f.comp g) a :=
  have : (map f).comp (map g) = map (f.comp g) := hom_ext (by simp)
  DFunLike.congr_fun this a

@[simp] lemma scalar_map (f : Cov E →ₗ[ℂ] Cov F) (a) : scalar (map f a) = scalar a :=
  have : scalar.comp (map f) = scalar := hom_ext (by simp)
  DFunLike.congr_fun this a

/-- Pullback of covectors by a real linear map. -/
@[expose] def pre (f : E →ₗ[ℝ] F) : Cov F →ₗ[ℂ] Cov E where
  toFun l := l.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pre_apply (f : E →ₗ[ℝ] F) (l v) : pre f l v = l (f v) := rfl

/-- Pullback by a real linear map. -/
def pull (f : E →ₗ[ℝ] F) : Blade F →ₐ[ℂ] Blade E := map (pre f)

lemma pull_eq_map (f : E →ₗ[ℝ] F) : pull f = map (pre f) := by rfl

@[simp] lemma pull_of (f : E →ₗ[ℝ] F) (l) : pull f (of l) = of (l.comp f) := map_of (pre f) l
@[simp] lemma pull_id (a : Blade E) : pull .id a = a := map_id a

lemma pull_pull (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] G) (a) :
    pull f (pull g a) = pull (g.comp f) a :=
  map_map (pre f) (pre g) a

@[simp] lemma scalar_pull (f : E →ₗ[ℝ] F) (a) : scalar (pull f a) = scalar a :=
  scalar_map _ a

/-- Parity. -/
def odd : Blade E →ₐ[ℂ] Blade E := map (-LinearMap.id)

lemma odd_eq_map : odd (E := E) = map (-LinearMap.id) := by rfl

@[simp] lemma odd_of (l : Cov E) : odd (of l) = -of l := by simp [odd]
@[simp] lemma scalar_odd (a : Blade E) : scalar (odd a) = scalar a := scalar_map _ _

@[simp] lemma odd_odd (a : Blade E) : odd (odd a) = a := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => simp [p]

lemma map_odd (f : Cov E →ₗ[ℂ] Cov F) (a) : map f (odd a) = odd (map f a) :=
  have : (map f).comp odd = odd.comp (map f) := hom_ext (by simp)
  DFunLike.congr_fun this a

lemma pull_odd (f : E →ₗ[ℝ] F) (a) : pull f (odd a) = odd (pull f a) := map_odd _ _

/-- Generators super-commute with every blade. -/
lemma of_mul (l : Cov E) (a : Blade E) : of l * a = odd a * of l := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => rw [mul_add, p,q,map_add,add_mul]
  | mul k _ p =>
    rw [← mul_assoc, of_swap, neg_mul, mul_assoc, p, map_mul, odd_of, mul_assoc, neg_mul]

lemma mul_of (a : Blade E) (l : Cov E) : a * of l = of l * odd a := by
  rw [of_mul, odd_odd]

open scoped ComplexConjugate

/-- Semilinear universal property for a scalar twist. -/
lemma exists_lift_twist {A : Type} [Ring A] [Algebra ℂ A] (σ : ℂ →+* ℂ)
    (f : Cov E → A)
    (add : ∀ l k, f (l+k) = f l + f k)
    (smul : ∀ z : ℂ, ∀ l, f (z • l) = σ z • f l)
    (sq : ∀ l, f l * f l = 0) :
    ∃ h : Blade E →+* A, (∀ z : ℂ, h (algebraMap ℂ _ z) = algebraMap ℂ _ (σ z)) ∧
      ∀ l, h (of l) = f l := by
  let := Algebra.compHom A σ
  let f' : Cov E →ₗ[ℂ] A := ⟨⟨f, add⟩, smul⟩
  exact ⟨(lift f' sq).toRingHom, (lift f' sq).commutes, lift_of f' sq⟩

/-- Covector conjugation. -/
@[expose] def barCov : Cov E →ₗ[ℝ] Cov E where
  toFun l := Complex.conjAe.toLinearMap.comp l
  map_add' _ _ := LinearMap.ext fun _ => map_add Complex.conjAe _ _
  map_smul' _ _ := LinearMap.ext fun _ => map_smul Complex.conjAe _ _

@[simp] lemma barCov_apply (l : Cov E) (v) : barCov l v = conj (l v) := rfl

@[simp] lemma barCov_smul (z : ℂ) (l : Cov E) : barCov (z • l) = conj z • barCov l := by
  ext; simp

@[simp] lemma barCov_barCov (l : Cov E) : barCov (barCov l) = l := by ext; simp

private lemma exists_bar :
    ∃ h : Blade E →ₐ[ℝ] Blade E, (∀ l, h (of l) = of (barCov l)) ∧
      ∀ z : ℂ, ∀ a, h (z • a) = conj z • h a := by
  obtain ⟨h,hc,hg⟩ := exists_lift_twist conj (fun l : Cov E => of (barCov l))
    (by simp) (by simp) (fun _ => of_sq _)
  let h' : Blade E →ₐ[ℝ] Blade E := {
    h with
    commutes' r := by
      change h _ = _
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (Blade E), hc]
      simp
  }
  refine ⟨h',hg, fun z a => ?_⟩
  change h _ = _ • h a
  rw [Algebra.smul_def, map_mul,hc,← Algebra.smul_def]

/-- Complex conjugation. Preserves product order. -/
def bar : Blade E →ₐ[ℝ] Blade E := exists_bar.choose

@[simp] lemma bar_of (l : Cov E) : bar (of l) = of (barCov l) := exists_bar.choose_spec.1 l

@[simp] lemma bar_smul (z : ℂ) (a : Blade E) : bar (z • a) = conj z • bar a :=
  exists_bar.choose_spec.2 z a

@[simp] lemma bar_bar (a : Blade E) : bar (bar a) = a := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => simp [p]

lemma bar_odd (a : Blade E) : bar (odd a) = odd (bar a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => simp [p]

lemma pull_bar (f : E →ₗ[ℝ] F) (a) : pull f (bar a) = bar (pull f a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p => rw [map_mul,map_mul,p,map_mul,map_mul,bar_of,pull_of,pull_of,bar_of]; rfl

@[simp] lemma scalar_bar (a : Blade E) : scalar (bar a) = conj (scalar a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul => simp

/-! ### Contraction -/

/-- Contraction in the first slot by a vector in the dual of covectors. -/
def contract : CVec E →ₗ[ℂ] Blade E →ₗ[ℂ] Blade E :=
  (rawBlade E).inner

variable (u v : CVec E)

@[simp] lemma contract_one : contract u 1 = 0 := (rawBlade E).inner_one u

lemma contract_of_mul (l) (a) :
    contract u (of l * a) = u l • a - of l * contract u a :=
  (rawBlade E).inner_mul u l a

@[simp] lemma contract_of (l) : contract u (of l) = u l • 1 := by
  simpa using contract_of_mul u l 1

lemma contract_odd (a) : contract u (odd a) = - odd (contract u a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => rw [map_add,map_add,p,q,map_add,map_add,neg_add]
  | mul _ _ p =>
    rw [map_mul,odd_of,neg_mul,map_neg,contract_of_mul,p,contract_of_mul]
    rw [map_sub,map_mul,odd_of,map_smul,mul_neg,neg_mul]

lemma contract_mul (a b) :
    contract u (a * b) = contract u a * b + odd a * contract u b := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q =>
    rw [add_mul, map_add,p,q,map_add, map_add,add_mul,add_mul,add_add_add_comm]
  | mul _ _ p =>
    rw [mul_assoc,contract_of_mul,p,contract_of_mul]
    rw [mul_add,map_mul,odd_of,neg_mul,neg_mul,sub_mul,smul_mul_assoc,mul_assoc,mul_assoc]
    exact (sub_add_eq_sub_sub ..).trans (sub_eq_add_neg ..)

@[simp] lemma contract_contract (a) : contract u (contract u a) = 0 := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p =>
    rw [contract_of_mul,map_sub,map_smul,contract_of_mul,p,mul_zero,sub_zero,sub_self]

lemma contract_swap (a) : contract u (contract v a) = - contract v (contract u a) := by
  apply eq_neg_of_add_eq_zero_left
  simpa using contract_contract (u+v) a

lemma contract_map (f : Cov F →ₗ[ℂ] Cov E) (a) :
    contract u (map f a) = map f (contract (u.comp f) a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p =>
    rw [map_mul,map_of,contract_of_mul,p,contract_of_mul]
    rw [map_sub,map_smul,map_mul,map_of,LinearMap.comp_apply]

/-- Evaluation of covectors. -/
@[expose] def vec : E →ₗ[ℝ] CVec E where
  toFun x := ⟨⟨fun l => l x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_add' _ _ := LinearMap.ext fun l => map_add l _ _
  map_smul' _ _ := LinearMap.ext fun l => map_smul l _ _

@[simp] lemma vec_apply (x : E) (l) : vec x l = l x := rfl

/-- Contraction by a real vector. -/
def cut : E →ₗ[ℝ] Blade E →ₗ[ℂ] Blade E := (contract.restrictScalars ℝ).comp vec

lemma cut_eq (x : E) : cut x = contract (vec x) := by rfl

variable (x y : E)

@[simp] lemma cut_one : cut x 1 = 0 := contract_one _
@[simp] lemma cut_of (l) : cut x (of l) = l x • 1 := contract_of _ _
lemma cut_mul (a b) : cut x (a * b) = cut x a * b + odd a * cut x b := contract_mul _ _ _
lemma cut_of_mul (l) (a) : cut x (of l * a) = l x • a - of l * cut x a :=
  contract_of_mul _ _ _
lemma cut_odd (a) : cut x (odd a) = -odd (cut x a) := contract_odd _ _
@[simp] lemma cut_cut (a) : cut x (cut x a) = 0 := contract_contract _ _
lemma cut_swap (a) : cut x (cut y a) = -cut y (cut x a) := contract_swap _ _ _

lemma cut_pull (f : E →ₗ[ℝ] F) (a) : cut x (pull f a) = pull f (cut (f x) a) :=
  contract_map (vec x) (pre f) a

lemma cut_bar (a) : cut x (bar a) = bar (cut x a) := by
  induction a using Blade.induction with
  | scalar => simp
  | add _ _ p q => simp [p,q]
  | mul _ _ p =>
    rw [map_mul,bar_of,cut_of_mul,p,cut_of_mul,map_sub,bar_smul,map_mul,bar_of,barCov_apply]

/-- The degree-one component as a covector. -/
def read : Blade E →ₗ[ℂ] Cov E where
  toFun a := {
    toFun := fun x => scalar (cut x a)
    map_add' := by simp
    map_smul' := by
      intro r y
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]
      rw [AlgHom.map_smul_of_tower]
  }
  map_add' a b := LinearMap.ext fun x => by simp
  map_smul' z a := LinearMap.ext fun x => by simp

lemma read_apply (a : Blade E) (w) : read a w = scalar (cut w a) := by rfl

@[simp] lemma read_of (l : Cov E) : read (of l) = l := by ext; simp [read_apply]
@[simp] lemma read_one : read (E := E) 1 = 0 := by ext; simp [read_apply]

lemma of_injective : Function.Injective (of (E := E)) :=
  Function.LeftInverse.injective read_of

lemma read_mul (a b : Blade E) :
    read (a*b) = scalar b • read a + scalar a • read b := by
  ext
  simp [read_apply,cut_mul,mul_comm]

@[simp] lemma read_pull (f : E →ₗ[ℝ] F) (a) : read (pull f a) = (read a).comp f := by
  ext; simp [read_apply, cut_pull]

@[simp] lemma read_bar (a : Blade E) : read (bar a) = barCov (read a) := by
  ext; simp [read_apply, cut_bar]

end Blade
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
