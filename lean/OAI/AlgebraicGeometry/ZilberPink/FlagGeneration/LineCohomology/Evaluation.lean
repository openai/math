module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentColumns
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Evaluation of Laurent polynomials

Plug in a nonzero complex z. Derivative and reciprocal formulas.
Similar also to Lattice.OrderBound; we make degree reversal explicit
for Laurent via `Bound`, `invert`.
-/

open LaurentPolynomial
open Polynomial hiding C eval₂
open Topology Filter Matrix

def knot (z : ℂ) : ℂˣ := if h : z ≠ 0 then .mk0 z h else 1

lemma knot_val {z} (h : z ≠ 0) : (knot z).val = z := by
  rw [knot, dite_eq_left h]; rfl

/-- Evaluation with zero sent to the default argument 1. -/
def laurentEval (z : ℂ) : LP ℂ →ₐ[ℂ] ℂ :=
  { eval₂ (RingHom.id _) (knot z) with
    commutes' := fun r => LaurentPolynomial.eval₂_C (RingHom.id ℂ) (knot z) r }

lemma laurentEval_C (z r) : laurentEval z (C r) = r := AlgHom.commutes (laurentEval z) r

lemma laurentEval_T {z} (h : z ≠ 0) (k : ℤ) : laurentEval z (T k) = z^k := by
  change eval₂ _ _ _ = _
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, knot_val h]

lemma laurentEval_poly {z} (h : z ≠ 0) (p : ℂ[X]) : laurentEval z p.toLaurent = p.eval z := by
  change eval₂ _ _ _ = _
  rw [eval₂_toLaurent, knot_val h]; rfl

lemma analytic_poly (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun t => p.eval t) z := by
  simpa using (analyticAt_id (𝕜 := ℂ) (z := z)).aeval_polynomial p

lemma laurentEval_trunc {z} (h : z ≠ 0) {p} (hp : Lo p 0) :
    laurentEval z p = (LaurentPolynomial.trunc p).eval z := by
  rw [← laurentEval_poly h, hp.from_trunc]

lemma laurentEval_invert {z} (h : z ≠ 0) (p : LP ℂ) :
    laurentEval z (invert p) = laurentEval z⁻¹ p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ih jh => rw [map_add,map_add,map_add,ih,jh]
  | C_mul_T n a =>
    rw [map_mul,map_mul,map_mul,invert_C,invert_T,laurentEval_C,laurentEval_C,
      laurentEval_T h,laurentEval_T (inv_ne_zero h),zpow_neg,inv_zpow]

lemma laurentEval_der {z} (h : z ≠ 0) (p) :
    HasDerivAt (fun t => laurentEval t p) (laurentEval z (dz p)) z := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q ih jh => simp_rw [map_add]; exact ih.add jh
  | C_mul_T n a =>
    simp_rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, dz_T, map_smul, laurentEval_T h]
    exact ((hasDerivAt_zpow n z (.inl h)).const_mul a).congr_of_eventuallyEq
      ((eventually_ne_nhds h).mono fun t ht => by simp only [laurentEval_T ht, smul_eq_mul])

lemma laurentEval_zero {s : Set ℂ} (i : s.Infinite) (h : ∀ z ∈ s, z ≠ 0) {p}
    (e : ∀ z ∈ s, laurentEval z p = 0) : p = 0 := by
  obtain ⟨k,f,w⟩ := exists_T_pow p
  have m := f.eq_zero_of_infinite_isRoot (i.mono fun z hz => by
    change f.eval z = 0
    rw [← laurentEval_poly (h z hz), w, map_mul, e z hz, zero_mul])
  rw [m,map_zero] at w
  exact (isUnit_T (R := ℂ) k).mul_left_inj.mp (by rw [← w, zero_mul])

/-- Turn around infinity at a given degree cap. -/
def turn (p : LP ℂ) (d : ℤ) : ℂ[X] := LaurentPolynomial.trunc (T d * invert p)

lemma turn_zero (p d) : (turn p d).eval 0 = cf d p := by
  rw [turn, ← coeff_zero_eq_eval_zero, coeff_truncLP, cf_T_mul, cf_invert, Nat.cast_zero,
    zero_sub, neg_neg]

lemma turn_eval {p d} (hp : Up p d) {z} (h : z ≠ 0) :
    (turn p d).eval z = z^d * laurentEval z⁻¹ p := by
  rw [turn, ← laurentEval_trunc h, map_mul, laurentEval_T h, laurentEval_invert h]
  exact ((Bound.T _).mul hp.invert_lo).mono (by omega)

variable {n : Type}

def evalColumn (z : ℂ) : Col n ℂ →ₗ[ℂ] n → ℂ where
  toFun := fun x => laurentEval z ∘ x
  map_add' := fun x y => funext fun i => map_add (laurentEval z) (x i) (y i)
  map_smul' := fun r x => funext fun i => map_smul (laurentEval z) r (x i)

lemma evalColumn_apply (z) (x : Col n ℂ) (i) : evalColumn z x i = laurentEval z (x i) := rfl

lemma evalColumn_smul (z a) (x : Col n ℂ) : evalColumn z (a • x) = laurentEval z a • evalColumn z x :=
  funext fun i => map_mul (laurentEval z) a (x i)

lemma evalColumn_mat [Fintype n] (z) (A : Matrix n n (LP ℂ)) (x) :
    evalColumn z (A *ᵥ x) = A.map (laurentEval z) *ᵥ evalColumn z x :=
  funext ((laurentEval z).toRingHom.map_mulVec A x)

lemma laurentEval_dot [Fintype n] (z) (x y : Col n ℂ) :
    laurentEval z (x ⬝ᵥ y) = evalColumn z x ⬝ᵥ evalColumn z y :=
  (laurentEval z).toRingHom.map_dotProduct x y
