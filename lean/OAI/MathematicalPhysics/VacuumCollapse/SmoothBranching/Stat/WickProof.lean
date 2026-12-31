module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickWickAPI
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wick multiplication and Gaussian tail estimates (proofs)

Proves `WickTheory`. The dimension-free moment bound uses just creation
and annihilation, Gaussian integration by parts, and Cauchy-Schwarz:
the chaos is an eigenfunction for the number operator, so its moment
can be controlled by the corresponding moment of the gradient vector,
one degree lower.

This supplies probabilistic ingredients of Rf3 and V.D5; see
`WickAPI` for the statements, including the filter-based usage.
The moment growth has to be controlled uniformly in the order of
the moment: we need a `√D` cost per slot even for failure probability
like exp(-cD). We include the argument from scratch (we need not
use the general hypercontractivity theorem).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickProof

set_option autoImplicit false

noncomputable section

section

open MvPolynomial Finset
open MeasureTheory

variable {K : Type}

local notation "𝕡" => MvPolynomial K ℝ

/-! ## Creation and annihilation -/

/-- Creation operator in the direction k, adjoint to partial differentiation.
Multiplication by the indeterminate is creation plus annihilation. -/
def create (k : K) : 𝕡 →ₗ[ℝ] 𝕡 :=
  LinearMap.mulLeft ℝ (X k) - (pderiv k).toLinearMap

theorem create_apply (k : K) (p : 𝕡) :
    create k p = X k * p - pderiv k p :=
  rfl

theorem pderiv_create (k : K) (p : 𝕡) :
    pderiv k (create k p) = p + create k (pderiv k p) := by
  rw [create_apply, map_sub, pderiv_mul, pderiv_X_self, one_mul, create_apply, add_sub_assoc]

/-- Hermite polynomial in one of the indeterminates. -/
def H (k : K) (n : ℕ) : 𝕡 :=
  Polynomial.aeval (X k) ((Polynomial.hermite n).map (Int.castRingHom ℝ))

theorem H_zero (k : K) : H k 0 = 1 := by
  simp [H, Polynomial.hermite_zero]

theorem H_succ (k : K) (n : ℕ) : H k (n+1) = create k (H k n) := by
  unfold H
  rw [create_apply, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, map_sub, map_mul, Polynomial.aeval_X,
    Derivation.map_aeval, pderiv_X_self, Polynomial.derivative_map, smul_eq_mul, mul_one]

theorem pderiv_H_of_ne {k j : K} (h : j ≠ k) (n : ℕ) : pderiv k (H j n) = 0 := by
  rw [H, Derivation.map_aeval, pderiv_X_of_ne h, smul_zero]

theorem pderiv_H (k : K) (n : ℕ) :
    pderiv k (H k n) = n • H k (n-1) := by
  induction n with
  | zero => rw [H_zero, pderiv_one, zero_smul]
  | succ n ih =>
    rw [H_succ, pderiv_create, ih, map_nsmul, Nat.add_sub_cancel, succ_nsmul', ← H_succ]
    cases n with
    | zero => simp only [zero_smul]
    | succ _ => rfl

variable {d : ℕ}

def mult (l : Fin d → K) (k : K) : ℕ := by
  classical
  exact (univ.filter fun i => l i = k).card

theorem mult_eq [DecidableEq K] (l : Fin d → K) (k : K) :
    mult l k = (univ.filter fun i => l i = k).card := by
  unfold mult
  congr!

theorem mult_insertNth [DecidableEq K] (l : Fin d → K) (i : Fin (d+1)) (k j : K) :
    mult (i.insertNth k l) j = mult l j + (if k = j then 1 else 0) := by
  rw [mult_eq, card_filter, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    add_comm, mult_eq, card_filter]
  simp only [Fin.insertNth_apply_succAbove]

variable [Fintype K]

/-- Product Hermite polynomial, indexed by a list of labels. -/
def W (l : Fin d → K) : 𝕡 :=
  ∏ k, H k (mult l k)

theorem eval_W (l : Fin d → K) (g : K → ℝ) :
    aeval g (W l) = wickWeight g l := by
  simp only [W, H, map_prod, ← Polynomial.aeval_algHom_apply, aeval_X]
  rfl

theorem W_empty (l : Fin 0 → K) : W l = 1 := by
  simp [W, mult, H_zero]

section
variable [DecidableEq K] (k : K)

def Woff (l : Fin d → K) : 𝕡 :=
  ∏ j ∈ univ.erase k, H j (mult l j)

theorem W_split (l : Fin d → K) : W l = H k (mult l k) * Woff k l :=
  (mul_prod_erase _ _ (mem_univ k)).symm

theorem Woff_insert (l : Fin d → K) (i : Fin (d+1)) :
    Woff k (i.insertNth k l) = Woff k l := by
  apply prod_congr rfl
  intro j hj
  rw [mult_insertNth, ite_eq_right (Ne.symm (mem_erase.mp hj).1), add_zero]

theorem pderiv_Woff (l : Fin d → K) :
    pderiv k (Woff k l) = 0 := by
  suffices ∀ s : Finset K, k ∉ s → pderiv k (∏ j ∈ s, H j (mult l j)) = 0 from
    this _ (notMem_erase _ _)
  intro s
  induction s using Finset.induction with
  | empty => intro; rw [prod_empty, pderiv_one]
  | @insert j s hj ih =>
    rw [mem_insert, not_or]
    rintro ⟨h, hs⟩
    rw [prod_insert hj, pderiv_mul, pderiv_H_of_ne (Ne.symm h), ih hs, zero_mul, mul_zero, add_zero]

end

theorem W_insert (l : Fin d → K) (i : Fin (d+1)) (k : K) :
    W (i.insertNth k l) = create k (W l) := by
  classical
  rw [W_split k, W_split k l, mult_insertNth, ite_eq_left rfl, Woff_insert, H_succ,
    create_apply, create_apply, pderiv_mul, pderiv_Woff, mul_zero, add_zero, sub_mul, mul_assoc]

/-- Annihilation is contraction against one slot (sum over all slots).
Together with creation, this gives the recursion we need for products. -/
theorem pderiv_W [DecidableEq K] (l : Fin (d+1) → K) (k : K) :
    pderiv k (W l) = ∑ i, if k = l i then W (i.removeNth l) else 0 := by
  rw [W_split k, pderiv_mul, pderiv_Woff, mul_zero, add_zero, pderiv_H, smul_mul_assoc]
  generalize he : H k (mult l k - 1) * Woff k l = u
  simp only [eq_comm (a := k)]
  rw [mult_eq, ← sum_const, ← sum_filter]
  apply sum_congr rfl
  intro i hi
  have hl : i.insertNth k (i.removeNth l) = l := by
    rw [← (mem_filter.mp hi).2, Fin.insertNth_removeNth, Function.update_eq_self]
  rw [← he]
  conv => lhs; rw [← hl]
  rw [mult_insertNth, ite_eq_left rfl, Nat.add_sub_cancel, Woff_insert, ← W_split]

theorem W_cons (k : K) (l : Fin d → K) :
    W (Fin.cons k l) = create k (W l) := by
  simpa [Fin.insertNth_zero] using W_insert l 0 k

theorem weight_cons [DecidableEq K] (g : K → ℝ) (k : K) (l : Fin (d+1) → K) :
    wickWeight g (Fin.cons k l) =
      g k * wickWeight g l -
      ∑ i, if k = l i then wickWeight g (i.removeNth l) else 0 := by
  rw [← eval_W, W_cons, create_apply, pderiv_W, map_sub, map_mul, aeval_X, map_sum]
  simp only [apply_ite (aeval g), map_zero, eval_W]

theorem weight_one (g : K → ℝ) (k : K) : wickWeight g (slots1 k) = g k := by
  have hk : slots1 k = Fin.cons k (Fin.elim0) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [← eval_W, hk, W_cons, W_empty, create_apply, pderiv_one, sub_zero, mul_one, aeval_X]

/-- Separate the label in one slot, using the indicated indexing
before and after removal. -/
theorem sum_split {A I J : Type} [AddCommMonoid A] [Fintype I] [Fintype J]
    (e : I ≃ (Fin (d+1) → K)) (e' : J ≃ (Fin d → K)) (i : Fin (d+1))
    (f : I → A) :
    ∑ l, f l = ∑ k, ∑ l, f (e.symm (i.insertNth k (e' l))) := by
  let s : K × J ≃ I := ((Equiv.refl K).prodCongr e').trans
    ((Fin.insertNthEquiv (fun _ => K) i).trans e.symm)
  rw [← Equiv.sum_comp s f, Fintype.sum_prod_type]
  rfl

theorem sum_trace {A I J : Type} [AddCommMonoid A] [Fintype I] [Fintype J]
    [DecidableEq K]
    (e : I ≃ (Fin (d+1) → K)) (e' : J ≃ (Fin d → K)) (i : Fin (d+1)) (k : K)
    (f : (Fin d → K) → I → A) :
    (∑ l, if k = e l i then f (i.removeNth (e l)) l else 0)
      = ∑ l, f (e' l) (e.symm (i.insertNth k (e' l))) := by
  rw [sum_split e e' i]
  simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.removeNth_insertNth,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]

/-! ## Products -/

section
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z] (g : K → ℝ)

/-- Multiply by a first chaos. Creation gives one extra slot.
Annihilation contracts away any of the original slots. -/
theorem iter {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ (Fin (d+1) → K)) (e' : J ≃ (Fin d → K))
    (f : K → I → Z) :
    wick1 g (fun k => wickEval e g (f k)) =
      wickEval (slotsCons e) g (fun p => f p.1 p.2) +
      wickEval e' g (fun l => ∑ i : Fin (d+1), ∑ k, f k (e.symm (i.insertNth k (e' l)))) := by
  classical
  have h (k) (l : I) : g k * wickWeight g (e l) =
      wickWeight g (slotsCons e (k,l)) +
      ∑ i, if k = e l i then wickWeight g (i.removeNth (e l)) else 0 := by
    rw [← sub_eq_iff_eq_add]
    exact (weight_cons ..).symm
  simp only [wick1, wickEval_apply, weight_one, Fintype.sum_prod_type, Finset.smul_sum,
    smul_smul, h, add_smul, Finset.sum_smul, ite_smul, zero_smul, sum_add_distrib]
  apply congrArg (_ + ·)
  conv => lhs; arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_trace e e' i k (fun l j => wickWeight g l • f k j)

theorem iter11 (f : K → K → Z) :
    wick1 g (fun i => wick1 g (f i)) =
      wick2 g (cross11₂ f) + cross11₀ f := by
  let z : Unit ≃ (Fin 0 → K) := ⟨fun _ => Fin.elim0, fun _ => (),
    fun _ => rfl, fun _ => Subsingleton.elim ..⟩
  refine (iter g slots1 z f).trans (congrArg (_ + ·) ?_)
  rw [wickEval_apply, Fintype.sum_unique, wickWeight_zero, one_smul, Fin.sum_univ_one]
  rfl

theorem iter12 (f : K → K × K → Z) :
    wick1 g (fun i => wick2 g (f i)) =
      wick3 g (cross12₃ f) + wick1 g (cross12₁ f) := by
  refine (iter g slots2 slots1 f).trans (congrArg (_ + ·) ?_)
  apply congrArg (wick1 g)
  funext l
  rw [Fin.sum_univ_two]
  rfl

theorem iter13' (f : K → K × K × K → Z) :
    wick1 g (fun i => wick3 g (f i)) =
      wick4 g (cross13₄ f) + wick2 g (cross13₂head f + cross13₂rest f) := by
  refine (iter g slots3 slots2 f).trans (congrArg (_ + ·) ?_)
  apply congrArg (wick2 g)
  funext l
  rw [Fin.sum_univ_three, add_assoc]
  rfl

theorem iter13 (f : K → K × K × K → Z) :
    wick1 g (fun i => wick3 g (f i)) =
      wick4 g (cross13₄ f) + wick2 g (cross13₂rest f) + wick2 g (cross13₂head f) := by
  rw [iter13', add_comm (cross13₂head f), map_add, add_assoc]

section
/-! To multiply second and third chaos, represent the second as a pair of
first-chaos slots i,j minus a trace. Multiply the third chaos first by the
j then by the i. One-step contractions: `viaJ` and `viaI` (plus a diagonal
to cancel the trace). -/

variable (f : K × K → K × K × K → Z)

def viaJ (i : K) : K × K → Z :=
  cross13₂head (fun j => f (i,j)) + cross13₂rest (fun j => f (i,j))

def viaI : K × K × K → Z :=
  fun k =>
    (∑ i : K, f (i, k.1) (i, k.2)) +
    (∑ i : K, f (i, k.1) (k.2.1, i, k.2.2)) +
    (∑ i : K, f (i, k.1) (k.2.1, k.2.2, i))

def diagonal : K × K × K → Z := ∑ i, f (i,i)

omit [Module ℝ Z] in
theorem two_steps : cross12₁ (viaJ f) = cross23₁ f := by
  funext k
  simp only [cross12₁, viaJ, Pi.add_apply, sum_add_distrib,
    cross13₂head, cross13₂rest, cross23₁, Fintype.sum_prod_type]
  exact rearrange _ _ _ _ _ _
where
  rearrange (a b c d e t : Z) :
      c + (a + b) + (e + (t + d)) = a + b + c + d + e + t := by abel

omit [Module ℝ Z] in
theorem one_step : viaI f + cross12₃ (viaJ f) = cross23₃ f := by
  funext k
  simp only [viaI, cross12₃, viaJ, Pi.add_apply, cross13₂head, cross13₂rest,
    cross23₃, add_assoc]

theorem multiply_i :
    wick1 g (fun i => wick4 g (cross13₄ (fun j => f (i,j)))) =
      wick5 g (cross23₅ f) + wick3 g (diagonal f + viaI f) := by
  refine (iter g slots4 slots3 (fun i => cross13₄ (fun j => f (i,j)))).trans
    (congrArg (_ + ·) ?_)
  apply congrArg (wick3 g)
  funext l
  rw [Fin.sum_univ_four, Pi.add_apply, diagonal, Finset.sum_apply]
  rw [viaI]
  simp only [add_assoc]
  rfl

theorem iter23 :
    wick2 g (fun p => wick3 g (f p)) =
      wick5 g (cross23₅ f) + wick3 g (cross23₃ f) + wick1 g (cross23₁ f) := by
  apply add_right_cancel (b := wick3 g (diagonal f))
  have h :
      wick2 g (fun p => wick3 g (f p)) + wick3 g (diagonal f) =
      wick1 g (fun i => wick1 g (fun j => wick3 g (f (i,j)))) := by
    rw [diagonal, map_sum]
    exact (iter11 g (fun i j => wick3 g (f (i,j)))).symm
  have hj :
      (fun i => wick1 g (fun j => wick3 g (f (i,j)))) =
      (fun i => wick4 g (cross13₄ (fun j => f (i,j)))) +
      (fun i => wick2 g (viaJ f i)) :=
    funext fun i => iter13' g (fun j => f (i,j))
  rw [h, hj, map_add, multiply_i, iter12 g (viaJ f), two_steps, ← one_step, map_add, map_add]
  exact rearrange _ _ _ _ _
where
  rearrange (a b c d e : Z) :
      a + (b + c) + (d + e) = a + (c + d) + e + b := by abel

end
end

/-! ## Gaussian integration by parts

We work with formal polynomials throughout: `expect_create` is the key
adjoint relation on this algebra. Thus one-variable integration by
parts on monomials will suffice, and we do not need a growth condition
to check in applications.
-/

def density (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (- (x^2) / 2)

theorem density_meas : Measurable (fun x => ENNReal.ofReal (density x)) := by
  unfold density
  fun_prop

theorem density_toReal (x : ℝ) :
    (ENNReal.ofReal (density x)).toReal = density x :=
  ENNReal.toReal_ofReal (by unfold density; positivity)

theorem density_deriv (x : ℝ) :
    HasDerivAt density (-(density x * x)) x := by
  have h : HasDerivAt (fun x : ℝ => -(x^2)/2) (-x) x := by
    convert! ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    simp; ring
  convert! h.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  rw [mul_neg, mul_neg, ← mul_assoc]; rfl

theorem integrable_density_pow (n : ℕ) :
    Integrable (fun x => density x * x^n) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (show 0 < (1 : ℝ)/2 by norm_num)
    (show (-1 : ℝ) < n from (show (-1:ℝ) < 0 by norm_num).trans_le (Nat.cast_nonneg n))
  convert! h.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  funext x
  rw [density, Real.rpow_natCast, show -(1/2)*x^2 = -(x^2)/2 by ring, mul_assoc]
  rw [mul_comm _ (x^n)]

def moment (n : ℕ) : ℝ := ∫ x, x^n ∂gaussOne

theorem moment_integrable (n : ℕ) : Integrable (fun x => x^n) gaussOne := by
  apply (integrable_withDensity_iff_integrable_smul' density_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [density_toReal, smul_eq_mul]
  exact integrable_density_pow n

theorem moment_density (n : ℕ) :
    moment n = ∫ x, density x * x^n := by
  refine (integral_withDensity_eq_integral_toReal_smul density_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top) (fun x => x^n)).trans ?_
  simp only [density_toReal, smul_eq_mul]

theorem moment_succ (n : ℕ) :
    moment (n+1) = n * moment (n-1) := by
  rw [moment_density, moment_density]
  have he (x : ℝ) : -(density x * x) * x^n = -(density x * x^(n+1)) := by
    rw [neg_mul, pow_succ', mul_assoc]
  have h₁ (x : ℝ) : density x * (n * x^(n-1)) = n * (density x * x^(n-1)) :=
    mul_left_comm ..
  have huv' : Integrable (fun x => density x * (n * x^(n-1))) := by
    simp only [h₁]
    exact (integrable_density_pow _).const_mul _
  have hu'v : Integrable (fun x => -(density x * x) * x^n) := by
    simp only [he]
    exact (integrable_density_pow _).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => density_deriv x) (fun x _ => hasDerivAt_pow n x)
    huv' hu'v (integrable_density_pow n)
  simp only [h₁, he, integral_neg, neg_neg, integral_const_mul] at h
  exact h.symm

theorem eval_monomial (n : K →₀ ℕ) (c : ℝ) (g : K → ℝ) :
    aeval g (monomial n c) = c * ∏ k, g k ^ n k := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul, aeval_C, map_prod, map_pow, aeval_X]
  rfl

theorem integrable (p : 𝕡) : Integrable (fun g => aeval g p) (gaussLaw K) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n c =>
    simp only [eval_monomial]
    exact (Integrable.fintype_prod (fun k => moment_integrable (n k))).const_mul _

/-- Expectation, acting on polynomials. -/
def expect : 𝕡 →ₗ[ℝ] ℝ where
  toFun p := ∫ g, aeval g p ∂(gaussLaw K)
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable p) (integrable q)
  map_smul' r p := by
    simp only [map_smul, RingHom.id_apply, integral_smul]

theorem expect_def (p : 𝕡) : expect p = ∫ g, aeval g p ∂(gaussLaw K) := rfl

theorem expect_mono {p q : 𝕡} (h : ∀ g : K → ℝ, aeval g p ≤ aeval g q) :
    expect p ≤ expect q :=
  integral_mono (integrable p) (integrable q) h

theorem expect_monomial (n : K →₀ ℕ) (c : ℝ) :
    expect (monomial n c) = c * ∏ k, moment (n k) := by
  simp only [expect_def, eval_monomial, integral_const_mul]
  exact congrArg (c * ·) (integral_fintype_prod_eq_prod fun k x => x ^ n k)

theorem expect_X_mul (k : K) (p : 𝕡) :
    expect (X k * p) = expect (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, map_add]
  | monomial n c =>
    rw [X, monomial_mul_monomial, one_mul, add_comm _ n, pderiv_monomial,
      expect_monomial, expect_monomial]
    conv => lhs; rw [← mul_prod_erase _ _ (mem_univ k)]
    conv => rhs; rw [← mul_prod_erase _ _ (mem_univ k)]
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, moment_succ]
    simp only [mul_assoc]
    refine congrArg (fun r => c * (n k * (moment (n k - 1) * r))) (prod_congr rfl fun j hj => ?_)
    rw [Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne (mem_erase.mp hj).1, add_zero, tsub_zero]

theorem expect_create (k : K) (p q : 𝕡) :
    expect (p * create k q) = expect (pderiv k p * q) := by
  rw [create_apply, mul_sub, mul_left_comm, map_sub, expect_X_mul,
    pderiv_mul, map_add, add_sub_cancel_right]

/-! ## Moment recursion

Consider a vector f of eigenfunctions of the number operator with
eigenvalue d > 0. Put X = |f|², Z = |∇f|², with Hilbert norms. Test
against Xⁿf and use integration by parts, the product rule and
Cauchy-Schwarz:

    d E[X^(n+1)] = E[⟨∇(Xⁿf),∇f⟩] ≤ (2n+1) E[Xⁿ Z].

Young then bounds the L^(n+1) norm of X by (2n+1)/d times that of Z
(`step`). We use the vector version so as not to lose dimension factors
when iterating on gradients (or reading out many coordinates).
-/

/-- Number operator (nonnegative sign convention). -/
def number : 𝕡 →ₗ[ℝ] 𝕡 :=
  ∑ k, (create k).comp (pderiv k).toLinearMap

theorem number_def (p : 𝕡) :
    number p = ∑ k, create k (pderiv k p) := by
  rw [number, LinearMap.sum_apply]
  rfl

theorem expect_number (p q : 𝕡) :
    expect (p * number q) = expect (∑ k, pderiv k p * pderiv k q) := by
  simp only [number_def, mul_sum, map_sum, expect_create]

theorem number_W (l : Fin (d+1) → K) :
    number (W l) = ((d:ℝ) + 1) • W l := by
  classical
  simp only [number_def, pderiv_W, map_sum, apply_ite (create _), map_zero]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  have he (i : Fin (d+1)) : create (l i) (W (i.removeNth l)) = W l := by
    rw [← W_insert _ i, Fin.insertNth_removeNth, Function.update_eq_self]
  simp only [he, sum_const, card_univ, Fintype.card_fin]
  rw [← Nat.cast_add_one, Nat.cast_smul_eq_nsmul]

variable {R : Type} [Fintype R]

def energy (f : R → 𝕡) : 𝕡 := ∑ i, f i ^ 2

def grad (f : R → 𝕡) : K × R → 𝕡 := fun p => pderiv p.1 (f p.2)

omit [Fintype K] in
theorem energy_nonneg (f : R → 𝕡) (g : K → ℝ) :
    0 ≤ aeval g (energy f) := by
  simp only [energy, map_sum, map_pow]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype K] in
theorem pderiv_energy (f : R → 𝕡) (k : K) :
    pderiv k (energy f) = 2 * ∑ i, f i * pderiv k (f i) := by
  simp only [energy, map_sum, pderiv_pow, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, mul_assoc, mul_sum]

def mixed (n : ℕ) (f : R → 𝕡) (k : K) : 𝕡 :=
  ∑ i, pderiv k (energy f ^ n * f i) * pderiv k (f i)

/-- For an eigenfunction, integration by parts transfers the expectation
to the gradient pairing. -/
theorem balance (n : ℕ) (f : R → 𝕡) (a : ℝ) (hf : ∀ i, number (f i) = a • f i) :
    a * expect (energy f ^ (n+1)) = expect (∑ k, mixed n f k) := by
  simp only [mixed]
  rw [sum_comm, map_sum]
  simp only [← expect_number, hf, mul_smul_comm, mul_assoc]
  rw [← map_sum, ← smul_sum, map_smul, smul_eq_mul, ← mul_sum, pow_succ]
  simp only [energy, pow_two]

omit [Fintype K] in
theorem mixed_expand (n : ℕ) (f : R → 𝕡) (k : K) :
    mixed n f k =
      energy f ^ n * energy (fun i => pderiv k (f i)) +
      (2 * n * energy f ^ (n-1)) * (∑ i, f i * pderiv k (f i)) ^ 2 := by
  simp only [mixed, pderiv_mul, add_mul, sum_add_distrib]
  conv =>
    lhs
    simp only [mul_assoc]
    rw [← mul_sum, ← mul_sum, add_comm]
  congr 1
  · simp only [energy, sq]
  · rw [pderiv_pow, pderiv_energy, ← mul_assoc _ 2, sq, mul_comm _ 2]
    simp only [mul_assoc]

omit [Fintype K] in
theorem mixed_le (n : ℕ) (f : R → 𝕡) (k : K) (g : K → ℝ) :
    aeval g (mixed n f k) ≤
      (2 * n + 1) * (aeval g (energy f) ^ n * aeval g (energy (fun i => pderiv k (f i)))) := by
  rw [mixed_expand]
  have h :
      (aeval g (∑ i, f i * pderiv k (f i))) ^ 2 ≤
        aeval g (energy f) * aeval g (energy (fun i => pderiv k (f i))) := by
    simp only [map_sum, map_mul, energy, map_pow]
    exact sum_mul_sq_le_sq_mul_sq ..
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat]
  exact aux n (energy_nonneg f g) h
where
  aux (n : ℕ) {x y s : ℝ} (hx : 0 ≤ x) (h : s^2 ≤ x*y) :
      x^n*y + (2*n*x^(n-1))*s^2 ≤ (2*n+1)*(x^n*y) := by
    calc
      _ ≤ x^n*y + (2*n*x^(n-1))*(x*y) := by gcongr
      _ = _ := by
        cases n with
        | zero => simp
        | succ _ =>
          rw [Nat.add_sub_cancel, pow_succ, add_mul, one_mul]
          simp only [mul_assoc]
          rw [add_comm]

theorem young (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n+1) * (x^n * y) ≤ n * x^(n+1) + y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (n+1) * x^n * (x-y)^2 := by positivity
    push_cast
    linear_combination mul_le_mul_of_nonneg_right ih hy + h

theorem promote (n : ℕ) (x y : 𝕡)
    (hx : ∀ g : K → ℝ, 0 ≤ aeval g x) (hy : ∀ g : K → ℝ, 0 ≤ aeval g y)
    (h : expect (x^(n+1)) ≤ expect (x^n * y)) :
    expect (x^(n+1)) ≤ expect (y^(n+1)) := by
  have h' :
      expect (((n:ℝ)+1) • (x^n * y)) ≤
      expect ((n:ℝ) • (x^(n+1)) + y^(n+1)) := by
    refine expect_mono fun g => ?_
    simp only [map_smul, map_mul, map_pow, map_add, smul_eq_mul]
    exact young n (hx g) (hy g)
  rw [map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul] at h'
  have h'' := (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n+1 by positivity)).trans h'
  rw [add_mul, one_mul] at h''
  exact le_of_add_le_add_left h''

/-- Control a chaos moment by the moment of the gradient. -/
theorem step (n : ℕ) (f : R → 𝕡) (a : ℝ) (ha : 0 < a)
    (hf : ∀ i, number (f i) = a • f i) :
    expect (energy f ^ (n+1)) ≤
      ((2*n+1)/a) ^ (n+1) * expect (energy (grad f) ^ (n+1)) := by
  let c : ℝ := (2*n+1)/a
  have hc : 0 ≤ c := by unfold c; positivity
  have he : a * c = 2*n+1 := mul_div_cancel₀ _ ha.ne'
  rw [← smul_eq_mul, ← map_smul, ← smul_pow]
  apply promote n _ (c • energy (grad f)) (energy_nonneg f)
  · intro g
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hc (energy_nonneg _ _)
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [balance n f a hf, ← smul_eq_mul, ← map_smul, mul_smul_comm, smul_smul, he]
  refine expect_mono fun g => ?_
  have hs :
      energy (grad f) = ∑ k, energy (fun i => pderiv k (f i)) := by
    simp only [energy, Fintype.sum_prod_type, grad]
  rw [map_sum, map_smul, map_mul, map_pow, hs, map_sum, smul_eq_mul, mul_sum, mul_sum]
  exact sum_le_sum fun k _ => mixed_le n f k g

/-! ## The moment bound

A Wick polynomial of degree d is an eigenfunction as above; its gradient
is Wick of degree d-1, with the ℓ² norm of the coefficients increasing
by at most a factor d. So iteration costs at most d!(2n+1)^d relative
to the squared norm of the coefficients.
-/

def chaos (a : (Fin d → K) → ℝ) : 𝕡 :=
  ∑ l, a l • W l

theorem number_chaos (a : (Fin (d+1) → K) → ℝ) :
    number (chaos a) = ((d : ℝ)+1) • chaos a := by
  simp only [chaos, map_sum, map_smul, number_W, smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

/-- Coefficients for a gradient component. -/
def lower (a : (Fin (d+1) → K) → ℝ) (k : K) (l : Fin d → K) : ℝ :=
  ∑ i : Fin (d+1), a (i.insertNth k l)

theorem pderiv_chaos (a : (Fin (d+1) → K) → ℝ) (k : K) :
    pderiv k (chaos a) = chaos (lower a k) := by
  classical
  simp only [chaos, map_sum, Derivation.map_smul, pderiv_W, smul_sum,
    smul_ite, smul_zero, lower, sum_smul]
  conv => lhs; rw [sum_comm]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_trace (Equiv.refl _) (Equiv.refl _) i k
    (fun l m => a m • W l)

theorem lower_sq (a : (Fin (d+1) → K) → ℝ) :
    (∑ k, ∑ l, lower a k l ^ 2) ≤ (d+1:ℝ)^2 * ∑ l, a l ^ 2 := by
  have h (k l) : lower a k l ^ 2 ≤
      (d+1:ℝ) * ∑ i : Fin (d+1), a (i.insertNth k l) ^ 2 := by
    simpa [lower] using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1)
      (fun i : Fin (d+1) => a (i.insertNth k l))
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => h k l).trans_eq ?_
  simp only [← mul_sum]
  rw [sq, mul_assoc]
  apply congrArg ((d+1:ℝ) * ·)
  conv => lhs; arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  have hs (i : Fin (d+1)) :
      (∑ k, ∑ l, a (i.insertNth k l) ^ 2) = ∑ l, a l ^ 2 :=
    (sum_split (Equiv.refl _) (Equiv.refl _) i (fun l => a l ^ 2)).symm
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]

theorem energy_empty_eval (a : R → (Fin 0 → K) → ℝ) (g : K → ℝ) :
    aeval g (energy (fun i => chaos (a i))) = ∑ i, ∑ l, a i l ^ 2 := by
  simp only [energy, chaos, Fintype.sum_unique, W_empty, map_sum, map_pow, map_smul, map_one,
    smul_eq_mul, mul_one]

/-- Dimension-free even moment estimate for homogeneous chaos.
`R` indexes the vector coordinates; there is no requirement to
symmetrize the coefficient tensor. -/
theorem moment_bound (n : ℕ) (a : R → (Fin d → K) → ℝ) :
    expect (energy (fun i => chaos (a i)) ^ (n+1)) ≤
      (d.factorial * (2*n+1:ℝ)^d * ∑ i, ∑ l, a i l ^ 2) ^ (n+1) := by
  induction d generalizing R with
  | zero =>
    simp only [expect_def, map_pow, energy_empty_eval, integral_const,
      probReal_univ, one_smul, Nat.factorial_zero, Nat.cast_one,
      pow_zero, one_mul, le_refl]
  | succ d ih =>
    have hd : (0 : ℝ) < d+1 := by positivity
    refine (step n _ _ hd (fun i => number_chaos (a i))).trans ?_
    let b (p : K × R) := lower (a p.2) p.1
    have hg : grad (fun i => chaos (a i)) = fun p => chaos (b p) :=
      funext fun p => pderiv_chaos (a p.2) p.1
    rw [hg]
    refine (mul_le_mul_of_nonneg_left (ih b) (by positivity)).trans ?_
    have hs :
        (∑ p, ∑ l, b p l ^ 2) ≤ (d+1:ℝ)^2 * ∑ i, ∑ l, a i l ^ 2 := by
      rw [Fintype.sum_prod_type, sum_comm, mul_sum]
      exact sum_le_sum fun i _ => lower_sq (a i)
    exact cost (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hs
where
  cost {d m : ℕ} {q A B : ℝ} (hq : 0 ≤ q) (hb : 0 ≤ B) (hs : B ≤ (d+1:ℝ)^2 * A) :
      (q / (d+1))^m * (d.factorial * q^d * B)^m ≤
        ((d+1).factorial * q^(d+1) * A)^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ q,
      div_mul_eq_mul_div, div_eq_iff (by positivity : (d:ℝ)+1 ≠ 0), sq]
    ring

/-! ## Tail

We can always take D ≥ 1. Choosing n = floor(qD), the failure probability
of the final bound is ≤ exp(-qD): indeed we test the energy X at threshold
S which is at least e times the bound on its L^(n+1) norm. This is possible
with S = const(d,q) D^d times the squared ℓ² bound on the coefficients.
-/

theorem good_of_moment {D S : ℝ} {q : ℕ} (p : 𝕡) (hp : ∀ g : K → ℝ, 0 ≤ aeval g p)
    (hS : 0 ≤ S) (h : expect p ≤ S * Real.exp (-(q * max 1 D))) :
    GaussGood D q {g | aeval g p ≤ S} := by
  rcases hS.eq_or_lt with he|hs
  · subst S
    rw [zero_mul, expect_def] at h
    have hae := (integral_eq_zero_iff_of_nonneg hp (integrable p)).mp
      (h.antisymm (integral_nonneg hp))
    have hz : gaussLaw K {g | aeval g p ≤ 0}ᶜ = 0 := ae_iff.mp (hae.mono fun _ h => h.le)
    rw [GaussGood, Measure.real, hz, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have sub : {g : K → ℝ | aeval g p ≤ S}ᶜ ⊆ {g | S ≤ aeval g p} :=
      fun g h => show S ≤ aeval g p from le_of_not_ge h
    refine (measureReal_mono sub (measure_ne_top (gaussLaw K) _)).trans ?_
    apply (mul_le_mul_iff_right₀ hs).mp
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall hp) (integrable p) _).trans h

theorem enlarge {D : ℝ} {q : ℕ} {s t : Set (K → ℝ)}
    (hs : GaussGood D q s) (h : s ⊆ t) : GaussGood D q t :=
  (measureReal_mono (Set.compl_subset_compl.mpr h) (measure_ne_top _ _)).trans hs

def tailCost (d q : ℕ) : ℝ :=
  Real.sqrt (d.factorial * (2*q+1 : ℝ)^d * Real.exp 1)

theorem tailCost_pos (d q : ℕ) : 0 < tailCost d q := by
  have := d.factorial_pos
  unfold tailCost
  positivity

theorem tailCost_bound {s A D : ℝ} {q n : ℕ} (hs : 0 ≤ s) (ha : s ≤ A^2)
    (hn : n = ⌊q * max 1 D⌋₊) :
    (d.factorial * (2*n+1:ℝ)^d * s) ^ (n+1) ≤
      ((tailCost d q * (A * Real.sqrt (max 1 D) ^ d)) ^ 2) ^ (n+1) *
        Real.exp (-(q * max 1 D)) := by
  have hD : 0 ≤ max 1 D := zero_le_one.trans (le_max_left ..)
  have hq : (2*n+1:ℝ) ≤ (2*q+1:ℝ) * max 1 D := by
    rw [hn, add_mul, one_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      (by norm_num)) (le_max_left ..)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have he : Real.exp (q * max 1 D) ≤ Real.exp 1 ^ (n+1) := by
    rw [← Real.exp_nat_mul, mul_one, hn, Nat.cast_add_one]
    exact Real.exp_le_exp.mpr (Nat.lt_floor_add_one _).le
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ d.factorial * ((2*q+1:ℝ) * max 1 D)^d * A^2 * Real.exp 1 := by gcongr
    _ = _ := by
      rw [tailCost, mul_pow _ _ 2, Real.sq_sqrt (by positivity), mul_pow A _ 2,
        pow_right_comm, Real.sq_sqrt hD, mul_pow]
      simp only [mul_assoc]
      rw [mul_comm _ (A^2 * _), mul_assoc (A^2), mul_left_comm (A^2) (Real.exp 1)]

theorem energy_tail {A D : ℝ} {q : ℕ} (a : R → (Fin d → K) → ℝ)
    (ha : (∑ i, ∑ l, a i l ^ 2) ≤ A^2) :
    GaussGood D q {g | aeval g (energy (fun i => chaos (a i))) ≤
      (tailCost d q * (A * Real.sqrt (max 1 D) ^ d)) ^ 2} := by
  let n := ⌊q * max 1 D⌋₊
  have ht := (moment_bound n a).trans (tailCost_bound
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ha rfl)
  refine enlarge (good_of_moment _ ?_ (pow_nonneg (sq_nonneg _) _) ht) ?_
  · intro g
    rw [map_pow]
    exact pow_nonneg (energy_nonneg _ _) _
  · intro g hg
    simp only [Set.mem_ofPred, map_pow] at hg ⊢
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero _) (sq_nonneg _) hg

/-! ## Complex coefficients and uniformity

We pass to complex coefficients by splitting into real and imaginary
parts. The main point of the factorization hypothesis: a tail bound
in ℓ², including over the extra port H in the factorization, is enough
to control *all* parameters, by Cauchy-Schwarz (see `contract`).

More precisely, the factorization need exist only on each finite set
of parameters. So first prove the claim when testing just a finite set
of parameters and a finite set of output coordinates. The bad event
is then an increasing union of the corresponding finite-test bad events;
these are open by continuity, and we can pass to the union even though
it need not be countable (`closed_family`).
-/

open Micro

def part (b : Bool) : ℂ →ₗ[ℝ] ℝ :=
  if b then Complex.reLm else Complex.imLm

theorem part_sq (z : ℂ) :
    (∑ b, part b z ^ 2) = ‖z‖ ^ 2 := by
  rw [Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

variable {I : Type} [Fintype I] (e : I ≃ (Fin d → K))

theorem part_eval (f : I → ℂ) (b : Bool) (g : K → ℝ) :
    aeval g (chaos (fun l => part b (f (e.symm l)))) = part b (wickEval e g f) := by
  simp only [chaos, map_sum, map_smul, eval_W, wickEval_apply, smul_eq_mul]
  conv => lhs; rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun i _ => by rw [Equiv.symm_apply_apply, mul_comm]

theorem complex_tail {A D : ℝ} {q : ℕ} (f : R → I → ℂ)
    (h : (∑ i, ∑ j, ‖f i j‖ ^ 2) ≤ A ^ 2) :
    GaussGood D q {g | (∑ i, ‖wickEval e g (f i)‖ ^ 2) ≤
      (tailCost d q * (A * Real.sqrt (max 1 D) ^ d)) ^ 2} := by
  let a (p : R × Bool) (l : Fin d → K) := part p.2 (f p.1 (e.symm l))
  have ha : (∑ p, ∑ l, a p l ^ 2) ≤ A ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
    rw [sum_comm]
    simp only [a, part_sq]
    exact Equiv.sum_comp e.symm (fun j => ‖f i j‖ ^ 2)
  refine enlarge (energy_tail a ha) ?_
  intro g hg
  simpa only [Set.mem_ofPred, energy, Fintype.sum_prod_type, map_sum, map_pow,
    a, part_eval, part_sq] using hg

theorem closed_family {D : ℝ} {q : ℕ} {B : Type}
    [SemilatticeSup B] [Nonempty B] (S : B → Set (K → ℝ))
    (hc : ∀ b, IsClosed (S b)) (hm : Antitone S)
    (h : ∀ b, GaussGood D q (S b)) :
    GaussGood D q (⋂ b, S b) := by
  have he (t : Set (K → ℝ)) :
      GaussGood D q t ↔ gaussLaw K tᶜ ≤ ENNReal.ofReal (Real.exp (-(q * max 1 D))) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).symm
  rw [he, (isClosed_iInter hc).isOpen_compl.measure_eq_iSup_isCompact]
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun ht' => ?_
  rw [Set.compl_iInter] at ht
  have hm' : Monotone (fun b => (S b)ᶜ) :=
    fun _ _ h => Set.compl_subset_compl.mpr (hm h)
  obtain ⟨b, hb⟩ := ht'.elim_directed_cover (fun b => (S b)ᶜ)
    (fun b => (hc b).isOpen_compl) ht hm'.directed_le
  exact (measure_mono hb).trans ((he _).mp (h b))

theorem continuous_eval (f : I → ℂ) :
    Continuous (fun g => wickEval e g f) := by
  simp only [wickEval_apply]
  simp only [← eval_W]
  have h (p : 𝕡) : Continuous (fun g : K → ℝ => aeval g p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)
  exact continuous_finsetSum _ fun i _ => (h (W (e i))).smul continuous_const

theorem contract {H : Type} [Fintype H] (g : K → ℝ)
    (t : H → I → ℂ) (u : Arr H) (hu : Ball 1 u 1)
    (f : I → ℂ) (hf : ∀ i, f i = ∑ h, t h i * u h) :
    ‖wickEval e g f‖ ^ 2 ≤ ∑ h, ‖wickEval e g (t h)‖ ^ 2 := by
  have he : wickEval e g f = ∑ h, wickEval e g (t h) * u h := by
    simp only [wickEval_apply, hf, smul_sum, ← smul_mul_assoc, sum_mul]
    exact sum_comm
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  apply mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _)
  simpa only [Wt.one_apply, one_mul, one_pow] using hu.bound univ

variable {P X : Type}

theorem finite_tail [MaskTheory] {D A : ℝ} {q : ℕ}
    {f : P → Arr (I × X)} (hf : Fac (mask false) f A)
    (s : Finset P) (t : Finset X) :
    GaussGood D q {g | ∀ p ∈ s,
      (∑ x ∈ t, ‖wickEval e g (fun i => f p (i,x))‖ ^ 2) ≤
      (tailCost d q * (A * Real.sqrt (max 1 D) ^ d)) ^ 2} := by
  obtain ⟨H, _, T, ht, hs⟩ := hf s
  have hb : Ball 1 T A := (MaskTheory.single (x := false)).mp ht
  let v (z : t × H) (i : I) := T ((i, z.1), z.2)
  have hv : (∑ z, ∑ i, ‖v z i‖ ^ 2) ≤ A ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (hb.bound ((univ ×ˢ t) ×ˢ univ))
    simp only [Wt.one_apply, one_mul, sum_product, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_attach t (fun x => ∑ h, ‖T ((i,x), h)‖ ^ 2)
  refine enlarge (complex_tail e v hv) ?_
  intro g hg p hp
  obtain ⟨u, hu, he⟩ := hs p hp
  simp only [Set.mem_ofPred, Fintype.sum_prod_type] at hg
  rw [← sum_attach]
  exact le_trans (sum_le_sum fun x _ =>
    contract e g (fun h => v (x,h)) u hu _ (fun i => he (i,x))) hg

theorem tail [MaskTheory] {D A : ℝ} {q : ℕ}
    {f : P → Arr (I × X)} (hf : Fac (mask false) f A) :
    GaussGood D q {g | ∀ p, Ball 1
      (wickEval e g (fun i x => f p (i,x)))
      (tailCost d q * (A * Real.sqrt (max 1 D)^d))} := by
  classical
  let r := tailCost d q * (A * Real.sqrt (max 1 D)^d)
  let s (b : Finset P × Finset X) :=
    {g | ∀ p ∈ b.1, (∑ x ∈ b.2, ‖wickEval e g (fun i => f p (i,x))‖^2) ≤ r^2}
  have hc (b) : IsClosed (s b) := by
    simp only [s, Set.ofPred_forall]
    refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun _ _ => (continuous_eval e _).norm.pow 2
  have hm : Antitone s := by
    intro b b' h g hg p hp
    exact (sum_le_sum_of_subset_of_nonneg h.2 (fun _ _ _ => sq_nonneg _)).trans
      (hg p (h.1 hp))
  refine enlarge (closed_family s hc hm (fun b => finite_tail e hf b.1 b.2)) ?_
  intro g hg p
  constructor
  · obtain ⟨H, _, T, hT, _⟩ := hf ∅
    have ha := ((MaskTheory.single (x := false)).mp hT).nonneg
    exact mul_nonneg (tailCost_pos _ _).le (mul_nonneg ha (pow_nonneg (Real.sqrt_nonneg _) _))
  · intro t
    simp only [Wt.one_apply, one_mul, wickEval_pi]
    exact Set.mem_iInter.mp hg ({p}, t) p (mem_singleton_self _)

public theorem theory [MaskTheory] : WickTheory where
  wickWeight_one := weight_one
  wickWeight_cons g _ k l := weight_cons g k l
  wick_iter11 := iter11
  wick_iter12 := iter12
  wick_iter13 := iter13
  wick_iter23 := iter23
  wick_tail d q := ⟨tailCost d q, tailCost_pos d q, by
    intro D K I P X _ _ e f a hf
    exact tail e hf⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.WickProof.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickProof
