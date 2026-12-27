module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightDefs
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Basis


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol

open CategoryTheory BSD.Bound
open Polynomial

section Moment

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] {A B : C}

/-- Moment functional on real polynomials. The moment on `X^n` is
`(-1)^n n!` times the coefficient of degree `n`. -/
def moment : Series A B ≃ₗ[ℝ] ℝ[X] →ₗ[ℝ] (A ⟶ B) :=
  (LinearEquiv.piCongrRight (fun n : ℕ => LinearEquiv.smulOfNeZero ℝ (A ⟶ B)
    ((-1)^n * n.factorial) (by simp [Nat.factorial_ne_zero]))).trans
      ((basisMonomials ℝ).constr ℝ)

lemma moment_X_pow (f : Series A B) (n : ℕ) :
    moment f (X^n) = ((-1:ℝ)^n * n.factorial) • f n := by
  rw [show X^n = (basisMonomials ℝ) n by simp [monomial_one_right_eq_X_pow]]
  rw [moment, LinearEquiv.trans_apply, Module.Basis.constr_basis]
  rfl

lemma moment_one_poly (f : Series A B) : moment f 1 = f 0 := by
  simpa using moment_X_pow f 0

lemma moment_to_coeff (f : Series A B) (n : ℕ) :
    ((-1:ℝ)^n * n.factorial)⁻¹ • moment f (X^n) = f n := by
  rw [moment_X_pow, inv_smul_smul₀ (by simp [Nat.factorial_ne_zero])]

lemma moment_eq_sum (f : Series A B) (p : ℝ[X]) :
    moment f p = ∑ n ∈ Finset.range (p.natDegree + 1),
      (p.coeff n * ((-1:ℝ)^n * n.factorial)) • f n := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, ← smul_eq_C_mul, map_smul, moment_X_pow, smul_smul]

lemma moment_ext {f g : Series A B} (h : ∀ p, moment f p = moment g p) : f = g :=
  moment.injective (LinearMap.ext h)

/-- A single atom at time `t`: `exp(-tz) f`. -/
def Formal.atom (t : ℝ) (f : A ⟶ B) : Series A B :=
  fun n => ((-t)^n / n.factorial) • f

lemma Formal.atom_apply (t : ℝ) (f : A ⟶ B) (n : ℕ) :
    atom t f n = ((-t)^n / n.factorial) • f := rfl

@[simp]
lemma moment_atom (t : ℝ) (f : A ⟶ B) (p : ℝ[X]) :
    moment (Formal.atom t f) p = p.eval t • f := by
  suffices moment (Formal.atom t f) = (leval t).smulRight f from
    DFunLike.congr_fun this p
  apply (basisMonomials ℝ).ext
  intro n
  simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, moment_X_pow, Formal.atom_apply,
    smul_smul]
  change (_ : ℝ) • f = (eval t (X^n)) • f
  rw [eval_X_pow, mul_assoc, mul_div_assoc', mul_comm (n.factorial : ℝ),
    mul_div_cancel_right₀ _ (by simp [Nat.factorial_ne_zero]), ← mul_pow]
  simp

@[simp]
lemma Formal.atom_zero_time (f : A ⟶ B) : atom 0 f = const f := by
  ext (_ | n) <;> simp [atom_apply]

@[simp]
lemma moment_const (f : A ⟶ B) (p : ℝ[X]) :
    moment (Formal.const f) p = p.eval 0 • f := by
  rw [← Formal.atom_zero_time, moment_atom]

/-- `exp(-tz)` times identity. -/
def Formal.time (A : C) (t : ℝ) : End (Formal.of A) :=
  atom t (𝟙 A)

lemma Formal.time_apply (A : C) (t : ℝ) (n : ℕ) :
    time A t n = ((-t)^n / n.factorial) • 𝟙 A := rfl

@[simp]
lemma moment_time (A : C) (t : ℝ) (p : ℝ[X]) :
    moment (Formal.time A t) p = p.eval t • 𝟙 A :=
  moment_atom ..

@[simp]
lemma Formal.time_zero (A : C) : time A 0 = 1 :=
  atom_zero_time (𝟙 A)

end Moment

/-- A polynomial bounded by 1 on a (possibly empty) closed interval. -/
def IsTest (a b : ℝ) (p : ℝ[X]) : Prop :=
  ∀ x ∈ Set.Icc a b, |p.eval x| ≤ 1

variable {I : Type*}

/-- Polynomial moment test index. -/
structure PMTest (a b : I → ℝ) where
  i : I
  p : ℝ[X]
  ok : IsTest (a i) (b i) p

/-- Polynomial moment weight on a family of series. The body is an
ordinary weight condition indexed by test polynomials. -/
def PMWeight {C : I → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
    [∀ i, Linear ℝ (C i)] [∀ i, CostCat (C i)] {A B : ∀ i, C i}
    (u a b w : I → ℝ) (F : ∀ i, Series (A i) (B i)) : Prop :=
  Weight (fun t : PMTest a b => |u t.i| + ell t.p.natDegree)
    (fun t => w t.i) (fun t => moment (F t.i) t.p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol
