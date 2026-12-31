module

public import OAI.AlgebraicGeometry.Langlands.TateEval
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# One-variable strict Tate series

We use `Unit` for the singleton set of variables.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

open Filter Topology

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- The `i`-th coefficient. -/
def coeffOne (i : ℕ) : TateAlg Unit A →ₗ[A] A := coeff (Finsupp.single () i)

lemma norm_coeffOne_le (x : TateAlg Unit A) (i : ℕ) : ‖coeffOne i x‖ ≤ ‖x‖ :=
  x.norm_coeff_le _

@[fun_prop] lemma continuous_coeffOne (i : ℕ) : Continuous (coeffOne (A := A) i) :=
  continuous_coeff _

private lemma single_val (d : Unit →₀ ℕ) : Finsupp.single () (d ()) = d := by
  ext
  simp

lemma coeffOne_ext {x y : TateAlg Unit A} (h : ∀ i, coeffOne i x = coeffOne i y) : x = y := by
  ext d
  simpa only [coeffOne, single_val] using h (d ())

lemma norm_le_iff_one {x : TateAlg Unit A} {r : ℝ} :
    ‖x‖ ≤ r ↔ ∀ i, ‖coeffOne i x‖ ≤ r := by
  refine ⟨fun h i => (norm_coeffOne_le x i).trans h,
    fun h => norm_le_iff.mpr (fun d => ?_)⟩
  simpa only [coeffOne, single_val] using h (d ())

lemma coeffOne_mul (i : ℕ) (x y : TateAlg Unit A) :
    coeffOne i (x * y) =
      ∑ p ∈ Finset.antidiagonal i, coeffOne p.1 x * coeffOne p.2 y := by
  rw [coeffOne, coeff_mul]
  symm
  refine Finset.sum_bij (fun p _ => (Finsupp.single () p.1, Finsupp.single () p.2))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · simpa only [Finset.mem_antidiagonal, ← Finsupp.single_add] using
      fun _ h => congrArg (Finsupp.single ()) h
  · rintro p _ q _ h
    exact Prod.ext (Finsupp.single_injective _ (Prod.mk.inj h).1)
      (Finsupp.single_injective _ (Prod.mk.inj h).2)
  · rintro ⟨d, e⟩ h
    refine ⟨(d (), e ()), Finset.mem_antidiagonal.mpr ?_, by simp [single_val]⟩
    simpa using DFunLike.congr_fun (Finset.mem_antidiagonal.mp h) ()

/-- Inclusion of polynomials (one variable). -/
def ofPolynomial : Polynomial A →ₐ[A] TateAlg Unit A :=
  Polynomial.aeval (X ())

@[simp] lemma ofPolynomial_X : ofPolynomial (A := A) Polynomial.X = X () :=
  Polynomial.aeval_X _

@[simp] lemma ofPolynomial_C (a : A) :
    ofPolynomial (Polynomial.C a) = algebraMap A (TateAlg Unit A) a :=
  Polynomial.aeval_C ..

lemma ofPolynomial_monomial (i : ℕ) (a : A) :
    ofPolynomial (Polynomial.monomial i a) = monomial (Finsupp.single () i) a := by
  rw [ofPolynomial, Polynomial.aeval_monomial, X_pow_eq_monomial,
      ← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one]

@[simp] lemma coeffOne_ofPolynomial (i : ℕ) (p : Polynomial A) :
    coeffOne i (ofPolynomial p) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add x y hx hy => simp [hx, hy]
  | monomial n a =>
    simp only [ofPolynomial_monomial, coeffOne, coeff_monomial,
      (Finsupp.single_injective _).eq_iff, Polynomial.coeff_monomial]

lemma ofPolynomial_injective : Function.Injective (ofPolynomial (A := A)) := by
  intro p q h
  ext i
  rw [← coeffOne_ofPolynomial, ← coeffOne_ofPolynomial, h]

lemma denseRange_ofPolynomial : DenseRange (ofPolynomial (A := A)) := by
  intro x
  refine mem_closure_of_tendsto (hasSum_monomial x) ?_
  refine Eventually.of_forall fun s => ?_
  exact ⟨∑ d ∈ s, Polynomial.monomial (d ()) (coeff d x),
    by simp [ofPolynomial_monomial, single_val]⟩

/-- Truncate a strict series below degree `n`. -/
def truncOne (n : ℕ) (x : TateAlg Unit A) : Polynomial A :=
  ∑ i ∈ Finset.range n, Polynomial.monomial i (coeffOne i x)

lemma coeff_truncOne (n : ℕ) (x : TateAlg Unit A) (i : ℕ) :
    (truncOne n x).coeff i = if i < n then coeffOne i x else 0 := by
  simp [truncOne, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

lemma degree_truncOne_lt (n : ℕ) (x : TateAlg Unit A) : (truncOne n x).degree < n :=
  (Polynomial.degree_lt_iff_coeff_zero ..).mpr fun i hi => by
    simp [coeff_truncOne, not_lt.mpr hi]

lemma ofPolynomial_truncOne (n : ℕ) (x : TateAlg Unit A)
    (h : ∀ i, n ≤ i → coeffOne i x = 0) :
    ofPolynomial (truncOne n x) = x := by
  apply coeffOne_ext
  intro i
  rw [coeffOne_ofPolynomial, coeff_truncOne]
  split
  · rfl
  · exact (h _ (by omega)).symm

end OAI.AlgebraicGeometry.Langlands.TateAlg
