module
import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial
public import OAI.NumberTheory.BSD.RADCOM.C15.SectionEval
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Evaluation and factorization of the small polynomial

We use `binary f h x y` with `x` the homogenizing variable.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C15

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- Evaluate the degree-h binary form from f, homogenizing in x. -/
@[expose] public noncomputable def binary (f : ℤ[X]) (h : ℕ) (x y : R) : R :=
  ∑ ij ∈ antidiagonal h, (f.coeff ij.1 : R) * (y^ij.1 * x^ij.2)

private lemma binary_eval (f : ℤ[X]) (h : ℕ) (x y : R) :
    binary f h x y = MvPolynomial.eval₂Hom (Int.castRingHom R) ![y,x] (f.homogenize h) := by
  rw [binary, homogenize, map_sum]
  refine sum_congr rfl fun ij _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp [Fin.prod_univ_two]

public theorem binary_val {S : Type*} [CommRing S]
    {D : Type*} [AddCommGroup D] {v : SectionEval D R S}
    {d : D} {x y : R} {x' y' : S} (hx : v.Val d x x') (hy : v.Val d y y')
    (f : ℤ[X]) (h : ℕ) :
    v.Val (h • d) (binary f h x y) (binary f h x' y') := by
  refine v.sum fun ij hij => ?_
  exact ((v.intCast _).mul ((hy.pow _).mul (hx.pow _))).cast
    (by rw [zero_add, ← add_nsmul, mem_antidiagonal.mp hij])

/-- Zero-test consequence of the Frobenius congruence over any ring. -/
public theorem SmallPolynomial.binary_pow {f : ℤ[X]} {S L h} (hf : SmallPolynomial S L h f)
    {q} (hq : q ∈ S)
    {x y : R} {a b k : ℕ}
    (ha : (x * y^q.val - y * x^q.val)^a = 0) (hb : (q.val : R)^b = 0)
    (hk : a + b ≤ (h / (q.val * L)) * k) :
    binary f h x y ^ k = 0 := by
  obtain ⟨A,B,hAB⟩ := hf.congruence q hq
  rw [binary_eval, hAB]
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_pow]
  apply sum_eq_zero
  intro i _
  rw [mul_pow, mul_pow _ _ (k-i), ← pow_mul, ← pow_mul (q.val : R)]
  by_cases hie : a ≤ (h / (q.val * L)) * i
  · rw [pow_eq_zero_of_le hie ha]
    simp
  · have hkb : b ≤ (h / (q.val * L)) * (k-i) := by
      rw [Nat.mul_sub]; omega
    rw [pow_eq_zero_of_le hkb hb]
    simp

private lemma factorAux {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* R)
    (x y : R) (ℓ : Option K → R)
    (h0 : ℓ none = x) (ha : ∀ a, ∃ c, ℓ (some a) = ι c * (y - ι a * x))
    {h : ℕ} {f : K[X]} (hne : f ≠ 0) (hd : f.natDegree ≤ h) :
    ∃ (l : List (Option K)) (c : K), l.length = h ∧
      (l.map ℓ).prod = ι c * MvPolynomial.eval₂Hom ι ![y,x] (f.homogenize h) := by
  induction h using Nat.strong_induction_on generalizing f with
  | h h ih =>
  by_cases hd0 : f.natDegree = 0
  · let a := f.coeff 0
    have he : f = C a := eq_C_of_natDegree_eq_zero hd0
    rw [he] at hne ⊢
    have hane : a ≠ 0 := fun hz => hne (by rw [hz, map_zero])
    refine ⟨List.replicate h none, a⁻¹, by simp, ?_⟩
    simp [h0, ← mul_assoc, ← map_mul, hane]
  cases h with
  | zero => omega
  | succ k =>
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hne]; exact_mod_cast hd0)
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr ha'
  have hx : X - C a ≠ 0 := left_ne_zero_of_mul hne
  have hg : g ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul hx hg, natDegree_X_sub_C] at hd
  have hg' : g.natDegree ≤ k := by omega
  obtain ⟨l,c,hk,he⟩ := ih k (by omega) hg hg'
  obtain ⟨d,hℓ⟩ := ha a
  refine ⟨some a :: l, d*c, by simp [hk], ?_⟩
  rw [List.map_cons, List.prod_cons, he, hℓ, show k+1 = 1+k by omega,
    homogenize_mul _ _ (by simp) hg']
  simp
  ring

/-- Factorization in the raw section ring with prescribed scaled linear forms.
For shortening, we need only this direction of divisibility (monomial product
in the ideal of the binary form), so even allow scaling by zero. -/
public theorem SmallPolynomial.binary_factor {f : ℤ[X]} {S L h} (hf : SmallPolynomial S L h f)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (ι : K →+* R)
    (x y : R) (ℓ : Option K → R)
    (h0 : ℓ none = x) (ha : ∀ a, ∃ c, ℓ (some a) = ι c * (y - ι a * x)) :
    ∃ (l : List (Option K)) (c : K), l.length = h ∧ (l.map ℓ).prod = ι c * binary f h x y := by
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hne : f.map (Int.castRingHom K) ≠ 0 := fun he =>
    hf.ne_zero (map_injective _ hinj (he.trans (Polynomial.map_zero _).symm))
  obtain ⟨l,c,hl,hc⟩ := factorAux ι x y ℓ h0 ha hne (natDegree_map_le.trans hf.degree)
  refine ⟨l,c,hl,?_⟩
  rw [hc, homogenize_map, MvPolynomial.eval₂Hom_map_hom, binary_eval,
    Subsingleton.elim (ι.comp _) (Int.castRingHom R)]

end OAI.NumberTheory.BSD.RADCOM.C15
