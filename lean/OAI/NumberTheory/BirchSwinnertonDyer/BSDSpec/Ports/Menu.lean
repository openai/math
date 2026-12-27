module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Plaza
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Survey
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Instances.Matrix

/-!
# Ports — coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

set_option autoImplicit false
open CategoryTheory Filter Laurent
open scoped TensorProduct Matrix
scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

def horizon : ℝ := 10 ^ 100

/-- Which (finite!) puncture sets to use: include all primes up to
a guard threshold. -/
def Guard (S : Finset Nat.Primes) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → horizon ^ 2 < Real.log p.val

/-- An integral based coefficient system:
integral lattice with basis indexed by ι; complex conjugation;
continuous Galois actions on its p-adic completions;
also specifying the reductions of those actions (`spin`). -/
structure Profile where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  conj : Matrix ι ι ℤ
  act (p : Nat.Primes) : G →* Matrix ι ι ℤ_[p]
  continuous_act (p) : Continuous (act p)
  A (p : Nat.Primes) (n : ℕ) : FiniteAb
  vector (p : Nat.Primes) (n) : (ι → ℤ_[p]) →+ (A p n).obj
  vector_surj (p n) : Function.Surjective (vector p n)
  vector_ker (p n x) : vector p n x = 0 ↔ ∃ y, (p.val ^ n : ℕ) • y = x
  spin (p n) (_g : G) : (A p n).obj ⟶ (A p n).obj
  lower (p) {n m : ℕ} (_h : m ≤ n) : (A p n).obj ⟶ (A p m).obj
  spin_vector (p n g x) : spin p n g (vector p n x) = vector p n (act p g *ᵥ x)
  lower_vector (p) {n m} (h : m ≤ n) (x) : lower p h (vector p n x) = vector p m x

attribute [instance] Profile.finite Profile.dec

def atPrime (p : Nat.Primes) {m n : Type} (M : Matrix m n ℤ) : Matrix m n ℤ_[p] :=
  M.map (Int.castRingHom _)

def Profile.Intertwines (X Y : Profile) (F : Matrix Y.ι X.ι ℤ) : Prop :=
  ∀ p g, Y.act p g * atPrime p F = atPrime p F * X.act p g

/-- A collection of coefficient systems.
Each `primary` one participates in the recipe for all sufficiently
large puncture sets (when eligible: `entry`). -/
structure Menu where
  j : SAC.Qbar →ₐ[ℚ] ℂ
  conjugation : G
  j_conjugation (x) : j (conjugation x) = starRingEnd ℂ (j x)
  Obj : Type
  [cat : SmallCategory Obj]
  [preadd : Preadditive Obj]
  repr : Obj → Profile
  act_conj (X p) : (repr X).act p conjugation = atPrime p (repr X).conj
  mat (X Y : Obj) : (X ⟶ Y) →+ Matrix (repr Y).ι (repr X).ι ℤ
  mat_id (X) : mat X X (𝟙 X) = 1
  mat_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mat X Z (f ≫ g) = mat Y Z g * mat X Y f
  mat_inj (X Y) : Function.Injective (mat X Y)
  mat_range (X Y) : Set.range (mat X Y) = {F | (repr X).Intertwines (repr Y) F}
  reduce {X Y : Obj} (_f : X ⟶ Y) (p n) :
    ((repr X).A p n).obj ⟶ ((repr Y).A p n).obj
  reduce_vector {X Y} (f : X ⟶ Y) (p n x) :
    reduce f p n ((repr X).vector p n x) = (repr Y).vector p n (atPrime p (mat X Y f) *ᵥ x)
  primary : ObjectProperty Obj
  entry (_S : Finset Nat.Primes) : ObjectProperty primary.FullSubcategory
  entry_mono : Monotone entry
  eventually_entry (X) : ∀ᶠ S in atTop, entry S X

attribute [instance] Menu.cat Menu.preadd

namespace Menu

variable (M : Menu)

abbrev Primary := M.primary.FullSubcategory

abbrev Entries (S) := (M.entry S).FullSubcategory

abbrev systemOf {S} (X : M.Entries S) : Profile := M.repr X.obj.obj

/-- Condition: at eligible coefficients, p-adic actions (p in S)
factor through the unramified-outside-S palette. -/
def Unramified : Prop :=
  ∀ S (X : M.Entries S), ∀ p ∈ S, ∀ g, Trivial S g → (M.systemOf X).act p g = 1

end Menu

/-! ## Complex-linear extension of coefficients -/

variable {C : Type*} [Category* C] [Preadditive C]
  {X Y Z : C}

abbrev Tx (X Y : C) := ℂ ⊗[ℤ] (X ⟶ Y)

def eye (X : C) : Tx X X := 1 ⊗ₜ 𝟙 X

def stack : Tx Y Z →ₗ[ℂ] Tx X Y →ₗ[ℂ] Tx X Z :=
  (LinearMap.baseChangeHom ℤ ℂ _ _ ∘ₗ (Linear.comp (S := ℤ) X Y Z).flip).liftBaseChange ℂ

lemma stack_tmul (a b : ℂ) (f : Y ⟶ Z) (g : X ⟶ Y) :
    stack (a ⊗ₜ f) (b ⊗ₜ g) = (a * b) ⊗ₜ (g ≫ f) :=
  rfl

lemma stack_eye (f : Tx X Y) : stack f (eye X) = f := by
  induction f using _root_.TensorProduct.inductionOn with
  | tmul => simp [eye, stack_tmul]
  | add _ _ hi hj => simp [hi, hj]

lemma eye_stack (f : Tx X Y) : stack (eye Y) f = f := by
  induction f using _root_.TensorProduct.inductionOn with
  | tmul => simp [eye, stack_tmul]
  | add _ _ hi hj => simp [hi, hj]

local instance (priority := 1100) (X : C) : Algebra ℤ (End X) :=
  Ring.toIntAlgebra _

def asTx : ℂ ⊗[ℤ] End X ≃ₗ[ℂ] Tx X X := LinearEquiv.refl _ _

lemma asTx_one : asTx 1 = eye X := rfl

lemma asTx_mul (f g : ℂ ⊗[ℤ] End X) :
    asTx (f * g) = stack (asTx f) (asTx g) := by
  induction f with
  | add _ _ hi hj => simp [add_mul, hi, hj]
  | tmul =>
    induction g with
    | add _ _ hi hj => simp only [mul_add, map_add, hi, hj]
    | tmul => rw [Algebra.TensorProduct.tmul_mul_tmul]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
