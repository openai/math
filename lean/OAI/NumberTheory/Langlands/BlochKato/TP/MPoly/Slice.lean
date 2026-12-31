module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Univariate slices of marker polynomials
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MPoly

open MvPolynomial
open scoped Polynomial

variable {μ R : Type*} [CommSemiring R]

variable (i : μ) (e : μ →₀ ℕ) (p : MvPolynomial μ R)

private def sliceAux : R[X] :=
  ∑ n ∈ Finset.range (degreeOf i p + 1), Polynomial.monomial n (p.coeff (e.update i n))

private theorem coeff_erase (n : ℕ) (hn : degreeOf i p < n) :
    p.coeff (e.update i n) = 0 := by
  classical
  by_contra h
  have := degreeOf_le_iff.mp (le_refl (degreeOf i p)) _ (mem_support_iff.mpr h)
  rw [Finsupp.update_apply, ite_eq_left rfl] at this
  exact hn.not_ge this

private theorem coeff_aux (n : ℕ) : (sliceAux i e p).coeff n = p.coeff (e.update i n) := by
  simp [sliceAux, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  intro h
  exact (coeff_erase i e p n h).symm

/-- Fixing exponents of all variables except `i` leaves a univariate slice. -/
def slice : MvPolynomial μ R →ₗ[R] R[X] where
  toFun := sliceAux i e
  map_add' := by intros; ext; simp [coeff_aux]
  map_smul' := by intros; ext; simp [coeff_aux]

@[simp] theorem coeff_slice (n : ℕ) :
    (slice i e p).coeff n = p.coeff (e.update i n) := coeff_aux ..

theorem coeff_slice_self : (slice i e p).coeff (e i) = p.coeff e := by simp

@[simp] theorem slice_update (n : ℕ) :
    slice i (e.update i n) p = slice i e p := by ext; simp

theorem natDegree_slice_le : (slice i e p).natDegree ≤ degreeOf i p :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
    (coeff_slice ..).trans (coeff_erase i e p n hn)

theorem slice_ext {p q : MvPolynomial μ R} (h : ∀ e, slice i e p = slice i e q) : p = q := by
  ext e
  rw [← coeff_slice_self i, ← coeff_slice_self i, h]

theorem slice_C_mul (a : R) :
    slice i e (C a * p) = Polynomial.C a * slice i e p := by
  ext; simp

theorem slice_X_mul :
    slice i e (X i * p) = Polynomial.X * slice i e p := by
  classical
  ext (_ | n)
  · simp [coeff_X_mul']
  · have h : e.update i (n+1) = Finsupp.single i 1 + e.update i n := by
      ext j
      rw [Finsupp.update_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.update_apply, eq_comm (a:=i)]
      split <;> omega
    simp [Polynomial.coeff_X_mul, h]

theorem slice_aeval_mul (f : R[X]) :
    slice i e (Polynomial.aeval (X i) f * p) = f * slice i e p := by
  induction f using Polynomial.induction_on with
  | C a => simpa using slice_C_mul i e p a
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, add_mul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, map_mul (Polynomial.aeval _), Polynomial.aeval_X,
      mul_assoc, slice_X_mul, h, ← mul_assoc]

def stems : Finset (μ →₀ ℕ) := by
  classical
  exact p.support.image (·.update i 0)

theorem stem_vanish (he : e ∈ stems i p) : e i = 0 := by
  classical
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  simp

theorem slice_eq_zero (he : e.update i 0 ∉ stems i p) : slice i e p = 0 := by
  classical
  ext n
  rw [coeff_slice, Polynomial.coeff_zero]
  by_contra h
  apply he
  exact Finset.mem_image.mpr ⟨_, mem_support_iff.mpr h, Finsupp.update_idem ..⟩

private theorem single (d : μ →₀ ℕ) (hd : d i = 0) [DecidableEq μ] :
    slice i e (monomial d (1:R)) = if d = e.update i 0 then 1 else 0 := by
  ext n
  rw [coeff_slice, coeff_monomial]
  cases n with
  | zero => split <;> simp [*]
  | succ n =>
    have h : d ≠ e.update i (n+1) := by
      intro h
      subst d
      simp at hd
    simp [h]
    split <;> simp [Polynomial.coeff_one]

theorem stitch (S : Finset (μ →₀ ℕ)) (hs : ∀ d ∈ S, d i = 0)
    (f : (μ →₀ ℕ) → R[X]) (hf : ∀ d, d i = 0 → d ∉ S → f d = 0) :
    ∃ q, ∀ e, slice i e q = f (e.update i 0) := by
  classical
  refine ⟨∑ d ∈ S, Polynomial.aeval (X i) (f d) * monomial d 1, ?_⟩
  intro e
  rw [map_sum]
  trans ∑ d ∈ S, if d = e.update i 0 then f d else 0
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [slice_aeval_mul, single i e d (hs d hd)]
    split <;> simp
  · simp
    intro h
    exact (hf _ (by simp) h).symm

theorem slice_transform {S : Type*} [CommSemiring S]
    (f : R[X] → S[X]) (hf : f 0 = 0) :
    ∃ q, ∀ e, slice i e q = f (slice i e p) := by
  obtain ⟨q,hq⟩ := stitch i (stems i p) (fun d hd => stem_vanish i d p hd)
      (fun d => f (slice i d p)) (by
        intro d hd h
        rw [slice_eq_zero, hf]
        rwa [← hd, Finsupp.update_self])
  exact ⟨_, fun e => by simpa using hq e⟩

theorem aeval_dvd_iff (f : R[X]) :
    Polynomial.aeval (X i) f ∣ p ↔ ∀ e, f ∣ slice i e p := by
  constructor
  · rintro ⟨q,rfl⟩ e
    rw [slice_aeval_mul]
    exact dvd_mul_right _ _
  · intro h
    classical
    let g (r : R[X]) : R[X] :=
      if hr : f ∣ r ∧ r ≠ 0 then hr.1.choose else 0
    obtain ⟨q,hq⟩ := slice_transform i p g (by simp [g])
    refine ⟨q, slice_ext i ?_⟩
    intro e
    rw [slice_aeval_mul, hq]
    by_cases hz : slice i e p = 0
    · simp [hz,g]
    rw [show g _ = _ from dite_eq_left ⟨h e,hz⟩]
    exact (h e).choose_spec

theorem slice_map {S : Type*} [CommSemiring S] (f : R →+* S) :
    slice i e (map f p) = Polynomial.map f (slice i e p) := by
  ext; simp [coeff_map]

theorem jet_dvd_iff {K : Type*} [CommRing K] (q : MvPolynomial μ K) (x : K) (k : ℕ) :
    (X i - C x) ^ k ∣ q ↔ ∀ e, (Polynomial.X - Polynomial.C x) ^ k ∣ slice i e q := by
  rw [← aeval_dvd_iff, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.MPoly
