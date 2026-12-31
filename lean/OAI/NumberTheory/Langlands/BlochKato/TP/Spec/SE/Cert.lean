module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Certificate input for P9 spectral extension.

Following Synthetic I §48. We work **after homogenization and denominator clearing**.
Variables `t_i` indexed by `Option ι`; later they can be thought of as wave packets near
radius `O(ε/N)`, momentum y near `(1/N) e_i` (`e_none=0`). Thus the common denominator
`D = ∏ i, t_i^(K*N)` translates by the constant y-vector `K`. Intermediate "atoms"
are polynomials in t with operator coefficients; commute as polynomials. Atoms are
drivers or passengers; more passengers allowed, but the short relations must be linear
in (overall) passenger count. Additional special atoms (extra letters) have long but
support-controlled power formulas.

Formal polynomial = noncommutative in atoms, commutative t. Multiplication order in
a certificate is immaterial through genuine evaluations, but *formal* expressions keep it.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE

open AddMonoidAlgebra

abbrev Poly (M Atom : Type*) :=
  AddMonoidAlgebra ℤ (M × Additive (FreeMonoid Atom))

namespace Poly

variable {M Atom A : Type*} [Ring A]

section Eval

variable [AddMonoid M]

/-- Substitute central t-monomials (`f`) and atoms (`g`). -/
def eval (f : Multiplicative M →* A) (hf : ∀ x a, Commute (f x) a) (g : Atom → A) :
    Poly M Atom →+* A :=
  liftNCRingHom (Int.castRingHom A) {
    toFun := fun x => f (.ofAdd x.toAdd.1) * FreeMonoid.lift g x.toAdd.2.toMul
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [toAdd_mul, Prod.fst_add, ofAdd_add, map_mul, Prod.snd_add, toMul_add]
      exact (hf _ _).mul_mul_mul_comm _ _
  } (fun _ _ => Int.cast_commute _ _)

@[simp] theorem eval_single (f : Multiplicative M →* A) (hf : ∀ x a, Commute (f x) a)
    (g : Atom → A) (x : M × Additive (FreeMonoid Atom)) (z : ℤ) :
    eval f hf g (single x z) =
      z * f (.ofAdd x.1) * FreeMonoid.lift g x.2.toMul := by
  rw [eval, liftNCRingHom_single, mul_assoc]
  rfl

end Eval

/-- Genuine expansion with given operator-valued atoms. -/
def expand [AddCommMonoid M] (g : Atom → AddMonoidAlgebra A M) :
    Poly M Atom →+* AddMonoidAlgebra A M :=
  eval (of A M) (fun _ => single_commute (add_comm _) (Commute.one_left)) g

@[simp] theorem expand_single [AddCommMonoid M] (g : Atom → AddMonoidAlgebra A M)
    (x : M × Additive (FreeMonoid Atom)) (z : ℤ) :
    expand g (single x z) =
      (z : AddMonoidAlgebra A M) * single x.1 1 * FreeMonoid.lift g x.2.toMul :=
  eval_single ..

/-- Bare t monomial. -/
def mono (x : M) : Poly M Atom :=
  single (x, 0) 1

end Poly

/-- Exponent for t. `none` auxiliary; the others indexed by axes. -/
abbrev Exp (ι : Type*) := Option ι → ℕ

def denom {ι Atom : Type*} (K N : ℕ) : Poly (Exp ι) Atom :=
  Poly.mono (fun _ => K * N)

abbrev Extras {T : Type*} (Atom : Type*) (wide : Set T) :=
  Atom ⊕ wide

/-- Counted as passenger? (Returns false also for special atoms.) -/
def pass {T Atom : Type*} {wide : Set T} (passenger : Atom → Bool) :
    Extras Atom wide → Bool :=
  Sum.elim passenger (fun _ => false)

/--
Formal data at a single scale. Prescribed transverse bounds for each letter
`t : T` are `y_i ≤ (B t i).1`, `-y_i ≤ (B t i).2`.
`K` denominator constant, `C` uniform bound. `δ` tolerance.
Further required: Atom, wide finite; K positive; L^100 ≤ N ≤ L^101;
operator algebra A separately priced.
-/
structure Cert {T ι : Type*} (B : T → ι → ℝ × ℝ) (wide : Set T)
    (K C L N : ℕ) (δ : ℝ) (A Atom : Type*) [Ring A] where
  passenger : Atom → Bool
  passengers : Nat.card {a // passenger a} ≤ L^203
  drivers : Nat.card {a // passenger a = false} ≤ L^120

  g : Extras Atom wide → AddMonoidAlgebra A (Exp ι)
  commute : ∀ a b, Commute (g a) (g b)
  g_bound : ∀ a, ∀ x ∈ (g (.inl a)).coeff.support, x ≠ 0 ∧ ∀ i, x i ≤ L
  g_wide : ∀ t, ∀ x ∈ (g (.inr t)).coeff.support, x ≠ 0 ∧ ∀ i, x i ≤ C * N

  letter : T → Poly (Exp ι) (Extras Atom wide)
  special : ∀ t : wide,
    letter t = single (0, .ofMul (FreeMonoid.of (.inr t))) 1

  direct_bound : ∀ t, t ∉ wide → ∀ x ∈ (letter t).coeff.support,
    (∀ i, x.1 i ≤ C * N) ∧ x.2.toMul.length ≤ L ∧
    (∀ a ∈ x.2.toMul.toList, a.isLeft)
  direct_slot : ∀ t, t ∉ wide → ∀ x ∈ (letter t).coeff.support, ∀ i,
    -(B t i).2 + K - δ ≤ (x.1 (some i) : ℝ) / N ∧
    (x.1 (some i) : ℝ) / N ≤ (B t i).1 + K + δ

  k : wide → ℕ
  k_pos : ∀ t, 0 < k t
  k_bound : ∀ t, k t ≤ L^C
  power : wide → Poly (Exp ι) (Extras Atom wide)
  power_eq : ∀ t, Poly.expand g (power t) = (g (.inr t)) ^ k t
  power_bound : ∀ t, ∀ x ∈ (power t).coeff.support,
    (∀ i, x.1 i ≤ k t * (C * N)) ∧ x.2.toMul.length ≤ k t * L ∧
    (∀ a ∈ x.2.toMul.toList, a.isLeft ∧ pass passenger a = false)
  power_slot : ∀ t, ∀ x ∈ (power t).coeff.support, ∀ i,
    -(B t i).2 + K - δ ≤ (x.1 (some i) : ℝ) / N / k t ∧
    (x.1 (some i) : ℝ) / N / k t ≤ (B t i).1 + K + δ

namespace Cert

variable {T ι : Type*} {B : T → ι → ℝ × ℝ} {wide : Set T}
  {K C L N : ℕ} {δ : ℝ} {A Atom : Type*} [Ring A]
  (c : Cert B wide K C L N δ A Atom)

/-- Short relation, of combined passenger degree at most one. -/
structure Relation (p : Poly (Exp ι) (Extras Atom wide)) : Prop where
  bound : ∀ x ∈ p.coeff.support,
    (∀ i, x.1 i ≤ L) ∧ x.2.toMul.length ≤ L ∧
    x.2.toMul.toList.countP (pass c.passenger) ≤ 1 ∧
    (∀ a ∈ x.2.toMul.toList, a.isLeft)
  vanish : Poly.expand c.g p = 0

/-- Certified expressions are linear combinations of shifted short relations.
No bound on number of summands or integer coefficients. Shifts arbitrary. -/
def certified : AddSubgroup (Poly (Exp ι) (Extras Atom wide)) :=
  AddSubgroup.closure {q | ∃ x p, c.Relation p ∧ q = Poly.mono x * p}

/-- Safe letter: numerator formula needs no passengers. The other condition for
an equation (besides `certified` above) is that the genuine expansion of its numerator
vanishes and all its letters are safe. -/
def safe (t : T) : Prop :=
  ∀ x ∈ (c.letter t).coeff.support,
    ∀ a ∈ x.2.toMul.toList, pass c.passenger a = false

end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
