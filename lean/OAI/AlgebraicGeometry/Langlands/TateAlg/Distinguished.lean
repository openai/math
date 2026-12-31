module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateOne
public import OAI.AlgebraicGeometry.Langlands.TateAlg.TateMax
import Mathlib.Algebra.Polynomial.Monic

/-!
# Distinguished strict series

One-variable series monic modulo elements of norm less than one.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TateAlg

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

/-- Integral series monic in degree `n` modulo the open unit ball. -/
structure Distinguished (n : ℕ) (x : TateAlg Unit A) : Prop where
  le : ‖x‖ ≤ 1
  monic : ‖coeffOne n x - 1‖ < 1
  high : ∀ i, n < i → ‖coeffOne i x‖ < 1

def oneOrder : MonomialOrder Unit where
  syn := ℕ
  toSyn :=
    { toFun := fun d => d ()
      invFun := Finsupp.single ()
      left_inv := by intro d; ext; simp
      right_inv := by intro n; simp
      map_add' := by intros; rfl }
  toSyn_monotone := fun _ _ h => h ()

lemma coeff_eq_coeffOne (d : Unit →₀ ℕ) :
    coeff (A := A) d = coeffOne (d ()) := by
  unfold coeffOne
  congr
  ext
  simp

lemma norm_lt_iff_one {x : TateAlg Unit A} {r : ℝ} :
    ‖x‖ < r ↔ ∀ i, ‖coeffOne i x‖ < r := by
  refine ⟨fun h i => (norm_coeffOne_le ..).trans_lt h, fun h => norm_lt_iff.mpr fun d => ?_⟩
  rw [coeff_eq_coeffOne]; exact h _

namespace Distinguished

open ArithmeticGeometry.Langlands

variable {n m : ℕ} {x y : TateAlg Unit A}

lemma add (hx : Distinguished n x) (hy : ‖y‖ ≤ 1)
    (h : ∀ i, n ≤ i → ‖coeffOne i y‖ < 1) :
    Distinguished n (x + y) := by
  refine ⟨NA.add_le hx.le hy, ?_, fun i hi => ?_⟩
  · rw [map_add, add_sub_right_comm]
    exact NA.add_lt hx.monic (h _ le_rfl)
  · rw [map_add]
    exact NA.add_lt (hx.high _ hi) (h _ hi.le)

lemma close (hx : Distinguished n x) (hy : ‖y - x‖ < 1) : Distinguished n y := by
  simpa using hx.add hy.le fun _ _ => (norm_coeffOne_le ..).trans_lt hy

variable [NormOneClass A]

lemma norm_coeff (hx : Distinguished n x) : ‖coeffOne n x‖ = 1 :=
  (NA.norm_eq (hx.monic.trans_eq norm_one.symm)).trans norm_one

lemma norm_eq (hx : Distinguished n x) : ‖x‖ = 1 :=
  le_antisymm hx.le (hx.norm_coeff.ge.trans (norm_coeffOne_le ..))

lemma last (hx : Distinguished n x) : Last oneOrder x (Finsupp.single () n) := by
  refine ⟨hx.norm_eq.symm ▸ zero_lt_one,
    hx.norm_coeff.trans hx.norm_eq.symm, fun d hd => ?_⟩
  rw [coeff_eq_coeffOne, hx.norm_eq]
  apply hx.high
  change Finsupp.single () n () < d () at hd
  simpa using hd

lemma X_pow (n : ℕ) : Distinguished n (X (A := A) () ^ n) := by
  rw [X_pow_eq_monomial]
  refine ⟨by simp, by simp [coeffOne], fun i hi => ?_⟩
  simp [coeffOne, coeff_monomial, (Finsupp.single_injective _).eq_iff, hi.ne]

lemma one : Distinguished 0 (1 : TateAlg Unit A) := by simpa using X_pow (A := A) 0

omit [NormOneClass A] in
lemma coeff_mul_isometry (hx : Distinguished n x) (a : A) :
    ‖a * coeffOne n x‖ = ‖a‖ := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  apply NA.norm_eq
  rw [← mul_sub_one]
  exact (norm_mul_le ..).trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hx.monic)

lemma mul (hx : Distinguished n x) (hy : Distinguished m y) :
    Distinguished (n + m) (x * y) := by
  obtain ⟨hxy, hlast⟩ := hx.last.mul hy.last (by
    change ‖coeffOne n x * coeffOne m y‖ = _
    rw [hy.coeff_mul_isometry, hx.norm_coeff, hx.norm_eq, hy.norm_eq, one_mul])
  rw [hx.norm_eq, hy.norm_eq, one_mul] at hxy
  refine ⟨hxy.le, NA.sub_trans_lt (y := coeffOne n x * coeffOne m y) ?_ ?_, ?_⟩
  · have := hx.last.coeff_mul_sub_lt hy.last
    rw [hx.norm_eq, hy.norm_eq, one_mul, ← Finsupp.single_add] at this
    exact this
  · refine NA.sub_trans_lt ?_ hx.monic
    rw [← mul_sub_one]
    exact (norm_mul_le ..).trans_lt (by rw [hx.norm_coeff, one_mul]; exact hy.monic)
  · intro i hi
    rw [← hxy]
    apply hlast.lt (Finsupp.single () i)
    change (Finsupp.single () n + Finsupp.single () m) () < Finsupp.single () i ()
    simpa

lemma pow (hx : Distinguished n x) (i : ℕ) : Distinguished (i * n) (x ^ i) := by
  induction i with
  | zero => simpa using one (A := A)
  | succ i ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul hx

lemma norm_mul_add (hx : Distinguished n x) (q r : TateAlg Unit A)
    (hr : ∀ i, n ≤ i → coeffOne i r = 0) :
    ‖q * x + r‖ = max ‖q‖ ‖r‖ := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  obtain ⟨d, hd⟩ := exists_last oneOrder hq
  obtain ⟨he, hl⟩ := hd.mul hx.last (by
    change ‖_ * coeffOne n x‖ = _
    rw [hx.coeff_mul_isometry, hd.eq, hx.norm_eq, mul_one])
  rw [hx.norm_eq, mul_one] at he
  by_cases h : ‖q‖ < ‖r‖
  · rw [NA.add_eq_right (he.trans_lt h), max_eq_right h.le]
  refine le_antisymm (NA.add_le (he.le.trans (le_max_left ..)) (le_max_right ..)) ?_
  rw [max_eq_left (not_lt.mp h)]
  have := norm_coeff_le (q * x + r) (d + Finsupp.single () n)
  rw [map_add, show coeff (d + Finsupp.single () n) r = 0 by
    rw [coeff_eq_coeffOne, hr _ (by simp)], add_zero, hl.eq, he] at this
  exact this

lemma exists_monic_close (hx : Distinguished n x) :
    ∃ p : Polynomial A, p.Monic ∧ p.degree = n ∧ ‖x - ofPolynomial p‖ < 1 := by
  have : Nontrivial A := ⟨0, 1, fun h => by simpa using congrArg norm h⟩
  have ht := degree_truncOne_lt n x
  refine ⟨Polynomial.X ^ n + truncOne n x, Polynomial.monic_X_pow_add ht, ?_,
    norm_lt_iff_one.mpr fun i => ?_⟩
  · rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rwa [Polynomial.degree_X_pow]
  · rw [map_sub, coeffOne_ofPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_truncOne]
    rcases lt_trichotomy i n with h | rfl | h
    · simp [h.ne, h]
    · simpa using hx.monic
    · simpa [h.ne', not_lt.mpr h.le] using hx.high i h

end Distinguished
end OAI.AlgebraicGeometry.Langlands.TateAlg
