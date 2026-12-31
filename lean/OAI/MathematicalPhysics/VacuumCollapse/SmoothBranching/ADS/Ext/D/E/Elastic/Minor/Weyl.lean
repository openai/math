module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Weyl perturbation lemma for the pocket-minor calculation

Suppose that at plane order, powers of derivatives and a power of some
parameter are payable as diagonal using an operator matrix. At higher
orders there's a perturbation to Weyl operators. We want a single
scalar that is payable as diagonal (to chosen precision), and that
reduces to a power of the parameter. Crucially that power must be
independent of the precision!

Method: determinant trick on the cokernel as **right** module,
using generation over the commutative coordinate polynomial ring;
then extract the constant via commutators in the annihilator.

All implemented with rectangular matrices. We don't construct the
Weyl algebra; the proof works in any image algebra.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open MvPolynomial

variable {Row Col d R : Type} {W : Type*} [CommRing R] [Ring W] [Algebra R W]

open scoped IsMulCommutative in
/-- Commuting families give polynomial homomorphisms into our ring. -/
public theorem fromPoly (x : d → W) (h : ∀ i j, Commute (x i) (x j)) :
    ∃ f : MvPolynomial d R →ₐ[R] W, ∀ i, f (X i) = x i := by
  let A := Algebra.adjoin R (Set.range x)
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact fun _ => h i j)
  let y (i : d) : A := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self _)⟩
  exact ⟨A.val.comp (aeval y), fun i => by rw [AlgHom.comp_apply, aeval_X]; rfl⟩

/-- The image-algebra conditions, stating generation by its induction
principle. -/
public structure Pair [DecidableEq d] (x D : MvPolynomial d R →ₐ[R] W) : Prop where
  comm (i j : d) :
    D (X i) * x (X j) = x (X j) * D (X i) + if i = j then 1 else 0
  generate (P : W → Prop)
    (coef : ∀ r : R, P (algebraMap R W r))
    (coord : ∀ i, P (x (X i)))
    (diff : ∀ i, P (D (X i)))
    (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) :
    ∀ a, P a

lemma map_C (x : MvPolynomial d R →ₐ[R] W) (r : R) : x (C r) = algebraMap R W r :=
  x.commutes _

section
variable [DecidableEq d] {x D : MvPolynomial d R →ₐ[R] W} (h : Pair x D)
include h

/-- Commutator with any coordinate polynomial. -/
lemma Pair.bracket (i : d) (p : MvPolynomial d R) :
    D (X i) * x p = x p * D (X i) + x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, pderiv_C, map_zero, add_zero]
    exact (Algebra.commutes _ _).symm
  | add p q hp hq =>
    rw [map_add, map_add, map_add, mul_add, hp, hq, add_mul]
    exact add_add_add_comm ..
  | mul_X p j hp =>
    have he : D (X i) * x (X j) = x (X j) * D (X i) + x (pderiv i (X j)) := by
      rw [h.comm]
      split
      · subst j; rw [pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm ‹_›), map_zero]
    rw [map_mul, ← mul_assoc, hp, add_mul, mul_assoc, he, mul_add,
      pderiv_mul, map_add, map_mul, map_mul, ← mul_assoc]
    exact (add_assoc ..).trans (congrArg (_ + ·) (add_comm _ _))

/-- Normal-order generation: for a predicate closed under addition
it suffices to test products D-part times x-part. -/
lemma Pair.normal (P : W → Prop) (add : ∀ a b, P a → P b → P (a+b))
    (base : ∀ p q, P (D p * x q)) (a : W) : P a := by
  let Q b := ∀ p q, P (D p * x q * b)
  have hx (z : MvPolynomial d R) : ∀ b, Q b → Q (x z * b) := by
    intro b hb p q
    rw [← mul_assoc, mul_assoc (D p), ← map_mul]
    exact hb _ _
  have step : ∀ w b, Q b → Q (w * b) := by
    refine h.generate _ ?_ (fun _ => hx _) ?_ ?_ ?_
    · intro r
      rw [← map_C x]
      exact hx _
    · intro i b hb p q
      have he : x q * D (X i) = D (X i) * x q + x (-(pderiv i q)) := by
        rw [map_neg, h.bracket, add_neg_cancel_right]
      rw [← mul_assoc, mul_assoc (D p), he, mul_add, ← mul_assoc,
        ← map_mul, add_mul]
      exact add _ _ (hb _ _) (hb _ _)
    · intro w v hw hv b hb p q
      rw [add_mul, mul_add]
      exact add _ _ (hw b hb p q) (hv b hb p q)
    · intro w v hw hv b hb
      rw [mul_assoc]
      exact hw _ (hv _ hb)
  have one : Q 1 := fun p q => by rw [mul_one]; exact base p q
  simpa only [map_one, one_mul, mul_one] using step a 1 one 1 1

end

lemma coeff_euler (p : MvPolynomial d R) (m : d →₀ ℕ) (i : d) :
    (X i * pderiv i p).coeff m = (m i : R) * p.coeff m := by
  classical
  rw [p.as_sum, map_sum, Finset.mul_sum, coeff_sum, coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [X_mul_pderiv_monomial, smul_monomial, coeff_monomial, coeff_monomial]
  split
  · subst n; exact nsmul_eq_mul ..
  · rw [mul_zero]

/-- A polynomial condition stable under differentiation, multiplication
and subtraction descends to the constant coefficient. Induct on support;
for any nonzero exponent, a normalized Euler subtraction removes that
monomial, leaving the constant alone. -/
lemma constant_descend [Algebra ℚ R]
    (P : MvPolynomial d R → Prop)
    (diff : ∀ p, P p → ∀ i, P (pderiv i p))
    (mul : ∀ p, P p → ∀ q, P (q*p))
    (sub : ∀ p q, P p → P q → P (p-q))
    (p : MvPolynomial d R) (hp : P p) :
    P (C (constantCoeff p)) := by
  classical
  induction h : p.support.card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : ∀ v ∈ p.support, v = 0
    · have : C (constantCoeff p) = p := by
        ext u
        rw [coeff_C]
        split
        · subst u; rfl
        · rename_i hne
          symm
          exact not_ne_iff.mp fun h₁ => hne (hz _ (mem_support_iff.mpr h₁)).symm
      exact this.symm ▸ hp
    push Not at hz
    obtain ⟨v, hv, hv0⟩ := hz
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h'
      exact hv0 (Finsupp.ext h')
    let r := algebraMap ℚ R ((v i : ℚ)⁻¹)
    have hr : r * (v i : R) = 1 := by
      simpa only [map_mul, map_natCast, map_one] using
        congrArg (algebraMap ℚ R) (inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hi))
    let q := p - C r * (X i * pderiv i p)
    have hq : P q := sub _ _ hp (mul _ (mul _ (diff _ hp _) _) _)
    have hs : q.support ⊆ p.support := by
      intro w hw
      rw [mem_support_iff] at hw ⊢
      intro hz'
      exact hw (by rw [coeff_sub, coeff_C_mul, coeff_euler, hz', mul_zero, mul_zero, sub_self])
    have hs' : q.support.card < n := by
      rw [← h]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset hs).mpr ⟨v, hv, ?_⟩
      rw [mem_support_iff, coeff_sub, coeff_C_mul, coeff_euler,
        ← mul_assoc, hr, one_mul, sub_self]; exact not_not.mpr rfl
    have hc : constantCoeff q = constantCoeff p := by
      rw [map_sub, map_mul, map_mul, constantCoeff_X, zero_mul, mul_zero, sub_zero]
    rw [← hc]
    exact ih _ hs' _ hq rfl

/-! ### Payments -/

variable {j k : Type}

section
variable [Fintype Col]

/-- Rectangular matrices payable up to error order r. -/
def pays (A : Matrix Row Col W) (r : R) (j : Type) : AddSubgroup (Matrix Row j W) where
  carrier := {M | ∃ B F, M = A*B + r • F}
  zero_mem' := ⟨0,0, by rw [smul_zero, Matrix.mul_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨B,F,rfl⟩ ⟨D,G,rfl⟩
    exact ⟨B+D,F+G, by rw [Matrix.mul_add, smul_add, add_add_add_comm]⟩
  neg_mem' := by
    rintro _ ⟨B,F,rfl⟩
    exact ⟨-B,-F, by rw [Matrix.mul_neg, smul_neg, neg_add]⟩

variable {A : Matrix Row Col W} {r : R}

lemma pays_mul [Fintype j] {M : Matrix Row j W} (hm : M ∈ pays A r j)
    (N : Matrix j k W) :
    M * N ∈ pays A r k := by
  obtain ⟨B,F,rfl⟩ := hm
  exact ⟨B*N, F*N, by rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]⟩

lemma pays_smul {M : Matrix Row j W} (hm : M ∈ pays A r j) (a : R) :
    a • M ∈ pays A r j := by
  obtain ⟨B,F,rfl⟩ := hm
  exact ⟨a • B, a • F, by rw [smul_add, Matrix.mul_smul, smul_comm a r]⟩

/-- If a coordinate polynomial lies in the right annihilator, so
does its constant coefficient. -/
lemma ann_constant [DecidableEq d] [Algebra ℚ R] [DecidableEq Row] [Fintype Row]
    {x D : MvPolynomial d R →ₐ[R] W} (h : Pair x D)
    (p : MvPolynomial d R)
    (hp : ∀ M : Matrix Row Row W, M * Matrix.scalar Row (x p) ∈ pays A r Row) :
    constantCoeff p • (1 : Matrix Row Row W) ∈ pays A r Row := by
  let P q := ∀ M : Matrix Row Row W, M * Matrix.scalar Row (x q) ∈ pays A r Row
  suffices h0 : P (C (constantCoeff p)) by
    have := h0 1
    rw [Matrix.one_mul, map_C] at this
    rwa [Algebra.smul_def, mul_one]
  refine constant_descend P ?_ ?_ ?_ p hp
  · intro p hp i M
    have he : x (pderiv i p) = D (X i) * x p - x p * D (X i) := by
      rw [h.bracket, add_sub_cancel_left]
    rw [he]
    rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc]
    exact (pays ..).sub_mem (hp _) (pays_mul (hp _) _)
  · intro p hp q M
    rw [map_mul, map_mul, ← mul_assoc]
    exact hp _
  · intro p q hp hq M
    rw [map_sub, map_sub, mul_sub]
    exact (pays ..).sub_mem (hp _) (hq _)

end

lemma normal_matrix [DecidableEq d] [DecidableEq j] [DecidableEq k] [Finite j] [Finite k]
    {x D : MvPolynomial d R →ₐ[R] W} (h : Pair x D)
    (P : Matrix j k W → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (base : ∀ i l m q, P (Matrix.single i l (D (monomial m 1) * x q))) :
    ∀ a, P a := by
  intro a
  refine a.induction_on' zero add ?_
  intro i l
  refine h.normal _ ?_ ?_
  · intro a b pa pb
    rw [Matrix.single_add]
    exact add _ _ pa pb
  · intro p q
    induction p using MvPolynomial.induction_on' with
    | monomial m r =>
      have hm : monomial m r = monomial m (1 : R) * C r := by
        change _ = _ * monomial 0 r
        rw [monomial_mul_monomial, one_mul, add_zero]
      rw [hm, map_mul, mul_assoc, map_C, ← map_C x, ← map_mul]
      exact base _ _ _ _
    | add p r hp hr =>
      rw [map_add, add_mul, Matrix.single_add]
      exact add _ _ hp hr

/-! ### First reduction to finitely many columns -/

def jet [Finite d] [DecidableEq Row] (m : ℕ) (D : MvPolynomial d R →ₐ[R] W) :
    Matrix Row (Row × (d → Fin m)) W :=
  Matrix.of fun i c =>
    if c.1 = i then D (monomial (Finsupp.equivFunOnFinite.symm (fun j => (c.2 j).val)) 1)
    else 0

section
variable [DecidableEq d] [DecidableEq Row] [Fintype d] [Fintype Row]
variable {x D : MvPolynomial d R →ₐ[R] W}

lemma jet_rep [DecidableEq j] {m : ℕ} {v : d →₀ ℕ} (hv : ∀ i, v i < m)
    (i : Row) (l : j) (q : MvPolynomial d R) :
    ∃ T : Matrix (Row × (d → Fin m)) j (MvPolynomial d R),
      Matrix.single i l (D (monomial v 1) * x q) = jet m D * T.map x := by
  let u : d → Fin m := fun i => ⟨v i, hv i⟩
  refine ⟨Matrix.single (i,u) l q, ?_⟩
  have hx : (Matrix.single (i,u) l q).map x = Matrix.single (i,u) l (x q) := by
    ext
    rw [Matrix.map_apply, Matrix.single_apply, Matrix.single_apply, apply_ite x, map_zero]
  rw [hx]
  ext a b
  rw [Matrix.single_apply]
  by_cases hl : b = l
  · subst b
    rw [Matrix.mul_single_apply_same, jet, Matrix.of_apply]
    have hu : Finsupp.equivFunOnFinite.symm (fun j => (u j).val) = v :=
      Finsupp.equivFunOnFinite.symm_apply_apply _
    simp only [and_true, hu, ite_mul, zero_mul]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]
    exact ite_eq_right fun h => hl h.2.symm

variable [Fintype Col]

omit [DecidableEq d] [Fintype d] in
lemma single_high {p : Matrix Row Col W} {τ e : R} {m : ℕ}
    (powers : ∀ i, e • Matrix.scalar Row (D (X i ^ m)) ∈ pays p τ Row)
    [DecidableEq j] {v : d →₀ ℕ} {a : d} (hv : m ≤ v a)
    (i : Row) (l : j) (z : W) :
    e • Matrix.single i l (D (monomial v 1) * z) ∈ pays p τ j := by
  let q : MvPolynomial d R := monomial (v - Finsupp.single a m) 1
  have hq : monomial v 1 = X a ^ m * q := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr hv)]
  rw [hq, map_mul, mul_assoc]
  have eq : ∀ r s : W,
      Matrix.single i l (r * s) = Matrix.scalar Row r * Matrix.single i l s := by
    intros; ext
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.single_apply,
      Matrix.single_apply, mul_ite, mul_zero]
  rw [eq, ← Matrix.smul_mul]
  exact pays_mul (powers a) _

end

lemma map_smul (x : MvPolynomial d R →ₐ[R] W) (e : R)
    (T : Matrix j k (MvPolynomial d R)) :
    (e • T).map x = e • T.map x :=
  Matrix.map_smul x _ (fun _ => _root_.map_smul x ..) _

section
variable [Fintype Col]

/-- Modulo payments and r, scalar e reduces all columns to
representatives V with coordinate-polynomial coefficients on the right. -/
def Reduces (p : Matrix Row Col W) [Fintype k]
    (V : Matrix Row k W) (x : MvPolynomial d R →ₐ[R] W) (e r : R) : Prop :=
  ∀ (j : Type) [Fintype j] (M : Matrix Row j W),
    ∃ T : Matrix k j (MvPolynomial d R), e • M - V * T.map x ∈ pays p r j

variable {p : Matrix Row Col W} {τ e : R} {x D : MvPolynomial d R →ₐ[R] W}

lemma first [Fintype d] [DecidableEq d] [Fintype Row] [DecidableEq Row]
    (h : Pair x D) {m : ℕ}
    (powers : ∀ i, e • Matrix.scalar Row (D (X i ^ m)) ∈ pays p τ Row) :
    Reduces p (jet m D) x e τ := by
  intro j _
  classical
  apply normal_matrix h
  · refine ⟨0, ?_⟩
    rw [Matrix.map_zero x (map_zero x), Matrix.mul_zero, smul_zero, sub_self]
    exact (pays ..).zero_mem
  · rintro M N ⟨T, hT⟩ ⟨S, hS⟩
    refine ⟨T+S, ?_⟩
    rw [Matrix.map_add x (_root_.map_add x), smul_add, Matrix.mul_add,
      add_sub_add_comm]
    exact (pays ..).add_mem hT hS
  · intro i l v q
    by_cases hlo : ∀ a, v a < m
    · obtain ⟨T, hT⟩ := jet_rep (D := D) (x := x) hlo i l q
      refine ⟨e • T, ?_⟩
      rw [map_smul, Matrix.mul_smul, hT, sub_self]
      exact (pays ..).zero_mem
    · push Not at hlo
      obtain ⟨a, hv⟩ := hlo
      refine ⟨0, ?_⟩
      rw [Matrix.map_zero x (map_zero x), Matrix.mul_zero, sub_zero]
      exact single_high powers hv _ _ _

variable [Fintype k] {V : Matrix Row k W}

lemma amplify (h : Reduces p V x e τ) (H : ℕ) :
    Reduces p V x (e ^ H) (τ ^ H) := by
  induction H with
  | zero =>
    rw [pow_zero, pow_zero]
    intro j _ M
    refine ⟨0, 0, M, ?_⟩
    rw [Matrix.map_zero x (map_zero x), Matrix.mul_zero, Matrix.mul_zero,
      sub_zero, zero_add]
  | succ H ih =>
    intro j _ M
    obtain ⟨T, B, F, hT⟩ := ih _ M
    obtain ⟨U, B', F', hU⟩ := h _ F
    refine ⟨e • T + τ^H • U, e • B + τ^H • B', F', ?_⟩
    rw [Matrix.map_add x (_root_.map_add x), map_smul, map_smul,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul]
    -- e times the old reduction, then reduce e times its error.
    rw [← sub_sub, pow_succ', mul_smul, ← smul_sub, hT, smul_add, smul_comm e,
      add_sub_assoc, ← smul_sub, hU, smul_add, ← add_assoc, ← mul_smul, pow_succ]

/-- A relation matrix with leading scalar (times e).
Here δ will be a multiple of a power of the frequency variable. -/
lemma relation [DecidableEq k] [Fintype Row] [DecidableEq Row] {δ r : R}
    (scale : δ • (1 : Matrix Row Row W) ∈ pays p τ Row)
    (h : Reduces p V x e r) :
    ∃ T : Matrix k k (MvPolynomial d R),
      V * ((e*δ) • (1 : Matrix k k (MvPolynomial d R)) - τ • T).map x ∈ pays p r k := by
  have hv := pays_mul scale V
  rw [Matrix.smul_mul, Matrix.one_mul] at hv
  obtain ⟨B, F, hb⟩ := hv
  obtain ⟨T, ht⟩ := h _ F
  refine ⟨T, ?_⟩
  rw [Matrix.map_sub x (map_sub x), map_smul, map_smul,
    Matrix.map_one x (map_zero x) (map_one x), Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, mul_smul, hb, smul_add, smul_comm e τ,
    add_sub_assoc, ← smul_sub, ← Matrix.mul_smul]
  apply (pays ..).add_mem _ (pays_smul ht τ)
  exact ⟨_, 0, (by rw [smul_zero, add_zero])⟩

end

/-! ### Determinant and annihilator -/

lemma map_scalar (x : MvPolynomial d R →ₐ[R] W) [Fintype k] [DecidableEq k]
    (f : MvPolynomial d R) :
    (Matrix.scalar k f).map x = Matrix.scalar k (x f) := by
  ext i l
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.diagonal_apply, apply_ite x, map_zero]

section
variable [Fintype Col] [Fintype k] [DecidableEq k]
variable {p : Matrix Row Col W} {r : R} {x D : MvPolynomial d R →ₐ[R] W}
variable {V : Matrix Row k W}

lemma det_paid (T : Matrix k k (MvPolynomial d R))
    (ht : V * T.map x ∈ pays p r k) :
    V * Matrix.scalar k (x T.det) ∈ pays p r k := by
  have ht' := pays_mul ht (T.adjugate.map x)
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_adjugate, Algebra.smul_def,
    mul_one] at ht'
  rw [← map_scalar]
  exact ht'

/-- Extend from representatives to arbitrary columns. -/
lemma extend_ann {f : MvPolynomial d R} {e : R}
    (h : Reduces p V x e r)
    (hv : V * Matrix.scalar k (x f) ∈ pays p r k)
    [Fintype j] [DecidableEq j] (M : Matrix Row j W) :
    M * Matrix.scalar j (x (C e * f)) ∈ pays p r j := by
  obtain ⟨T, ht⟩ := h _ M
  have mix := pays_mul ht (Matrix.scalar j (x f))
  rw [Matrix.sub_mul, Matrix.mul_assoc] at mix
  have commute : T.map x * Matrix.scalar j (x f) = Matrix.scalar k (x f) * T.map x := by
    ext
    rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.map_apply, ← map_mul, ← map_mul, mul_comm _ f]
  rw [commute, ← Matrix.mul_assoc] at mix
  have add := (pays ..).add_mem mix (pays_mul hv (T.map x))
  rw [sub_add_cancel] at add
  rw [map_mul, map_mul, map_C, ← Matrix.mul_assoc]
  have : M * Matrix.scalar j (algebraMap R W e) = e • M := by
    ext
    rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.smul_apply, Algebra.smul_def,
      Algebra.commutes]
  rwa [this]

end

lemma coeff_det [Fintype k] [DecidableEq k] (δ τ : R) (T : Matrix k k (MvPolynomial d R)) :
    ∃ b, constantCoeff (δ • (1 : Matrix k k (MvPolynomial d R)) - τ • T).det =
      δ ^ Fintype.card k + τ * b := by
  let I := Ideal.span ({τ} : Set R)
  let q := Ideal.Quotient.mk I
  let s := q.comp (constantCoeff (σ := d))
  let A := δ • (1 : Matrix k k (MvPolynomial d R)) - τ • T
  have hz : q τ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self τ)
  have hs (r : R) : s (C r) = q r := by simp only [s, RingHom.comp_apply, constantCoeff_C]
  have mapA : s.mapMatrix A = q δ • (1 : Matrix k k (R ⧸ I)) := by
    ext i j
    change s ((δ • (1 : Matrix k k (MvPolynomial d R)) - τ • T) i j) = _
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Algebra.smul_def,
      Algebra.smul_def τ, map_sub, map_mul, map_mul]
    change s (C δ) * _ - s (C τ) * _ = _
    rw [hs, hs, hz, zero_mul, sub_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.one_apply, apply_ite s, map_one, map_zero]
  have eq : q (constantCoeff A.det) = q (δ ^ Fintype.card k) := by
    change s A.det = _
    rw [s.map_det, mapA, Matrix.det_smul, Matrix.det_one, mul_one, map_pow]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  exact ⟨b, by rw [← hb, add_sub_cancel]⟩

variable [Algebra ℚ R] [Fintype d] [DecidableEq d] [Fintype Row]
    [DecidableEq Row] [Fintype Col]

/-- Suppose A can pay on the diagonal:
* powers of derivative operators, and
* a power of ζ,

each with coefficient e and up to multiples of τ.
Then it can pay one **central** minor to precision τ^H; modulo τ
this minor is a power of e times a power of ζ. The ζ exponent is
independent of H. -/
public theorem perturb {x D : MvPolynomial d R →ₐ[R] W} (h : Pair x D)
    (A : Matrix Row Col W) (τ ζ e : R) (m H : ℕ)
    (spatial : ∀ i, ∃ B F, e • Matrix.scalar Row (D (X i ^ m)) = A*B + τ • F)
    (axial : ∃ B F, (e * ζ^m) • (1 : Matrix Row Row W) = A*B + τ • F) :
    ∃ (a : ℕ) (b : R), ∃ B F,
      let k := m * Fintype.card (Row × (d → Fin m))
      (e^a * ζ^k + τ*b) • (1 : Matrix Row Row W) = A*B + (τ^H) • F := by
  let q := Fintype.card (Row × (d → Fin m))
  change ∀ i, e • Matrix.scalar Row (D (X i ^ m)) ∈ pays A τ Row at spatial
  change (e * ζ^m) • (1 : Matrix Row Row W) ∈ pays A τ Row at axial
  have red := amplify (first h spatial) H
  obtain ⟨T, ht⟩ := relation axial red
  let z := e^H * (e * ζ^m)
  let L := z • (1 : Matrix _ _ (MvPolynomial d R)) - τ • T
  have gen := det_paid L ht
  have endgame := ann_constant h _ (extend_ann red gen)

  obtain ⟨b, hb⟩ := coeff_det z τ T
  change constantCoeff L.det = z^q + τ*b at hb
  rw [map_mul, constantCoeff_C, hb, mul_add, mul_left_comm _ τ] at endgame
  have hz : e^H * z^q = e^(H+(H+1)*q) * ζ^(m*q) := by
    unfold z
    rw [← mul_assoc (e^H), ← pow_succ, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  rw [hz] at endgame
  exact ⟨_,_,endgame⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Weyl
