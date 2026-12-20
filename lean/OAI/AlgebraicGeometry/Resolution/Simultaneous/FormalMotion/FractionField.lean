module

public import Mathlib.RingTheory.Localization.FractionRing
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Basic

/-!
# Contraction extends to the fraction field

If weighted Taylor coefficients are non-expanding on A then they are so on K = frac(A),
by the higher Leibniz rule. Same for strict contraction.
-/

open OAI.RingTheory

public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable (σ : FormalMotion A)

open Finset

/-- Control a coefficient of x via coefficients of the numerator xy, the denominator y,
and lower-order coefficients of x. -/
lemma coeff_via_denominator (m : LogValuation K Γ) (c : Γ) (x y : K) (j : ℕ) :
    m (σ.taylor j x) + ↑(j • c) + m y = m (σ.taylor j (x * y)) + ↑(j • c) ∨
      ∃ a b : ℕ, a + b = j ∧ 0 < b ∧ m (σ.taylor j x) + ↑(j • c) + m y ≤
        (m (σ.taylor a x) + ↑(a • c)) + (m (σ.taylor b y) + ↑(b • c)) := by
  by_cases h : ∀ ab ∈ antidiagonal j, ab ≠ (j,0) →
      m (σ.taylor ab.1 x * σ.taylor ab.2 y) < m (σ.taylor j x * σ.taylor 0 y)
  · left
    have mem : (j,0) ∈ antidiagonal j := mem_antidiagonal.mpr (add_zero j)
    rw [taylor_mul, m.map_sum_eq_of_lt mem h]
    simp [add_right_comm]
  · right
    push Not at h
    obtain ⟨⟨a,b⟩, hm, hn, h⟩ := h
    have e : a + b = j := mem_antidiagonal.mp hm
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact False.elim (hn (Prod.ext (by simpa using e) rfl))
      · exact hb
    refine ⟨a,b,e,hb,?_⟩
    rw [taylor_zero, m.map_mul, m.map_mul] at h
    rw [add_right_comm, add_add_add_comm, ← WithBot.coe_add, ← add_nsmul, e]
    exact add_le_add h le_rfl

variable {m : LogValuation K Γ} {c : Γ}

lemma taylor_le_of_mul {x y : K} (hy : y ≠ 0)
    (hxy : ∀ j, m (σ.taylor j (x * y)) + ↑(j • c) ≤ m (x * y))
    (hyd : ∀ j, m (σ.taylor j y) + ↑(j • c) ≤ m y) (j : ℕ) :
    m (σ.taylor j x) + ↑(j • c) ≤ m x := by
  induction j using Nat.strong_induction_on with | h j ih =>
  apply (WithBot.add_le_add_iff_right (m.ne_bot hy)).mp
  rcases σ.coeff_via_denominator m c x y j with e | ⟨a,b,e,hb,he⟩
  · rw [e, ← m.map_mul]
    exact hxy j
  · exact he.trans (add_le_add (ih a (by omega)) (hyd b))

lemma taylor_lt_of_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ∀ j, 0 < j → m (σ.taylor j (x * y)) + ↑(j • c) < m (x * y))
    (hyd : ∀ j, 0 < j → m (σ.taylor j y) + ↑(j • c) < m y) {j : ℕ} (hj : 0 < j) :
    m (σ.taylor j x) + ↑(j • c) < m x := by
  induction j using Nat.strong_induction_on with | h j ih =>
  apply (WithBot.add_lt_add_iff_right (m.ne_bot hy)).mp
  rcases σ.coeff_via_denominator m c x y j with e | ⟨a,b,e,hb,he⟩
  · rw [e, ← m.map_mul]
    exact hxy j hj
  · have ha : m (σ.taylor a x) + ↑(a • c) ≤ m x := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · exact (ih a (by omega) ha).le
    exact lt_of_le_of_lt (he.trans (add_le_add ha le_rfl))
      (WithBot.add_lt_add_left (m.ne_bot hx) (hyd b hb))

private lemma exists_denominator (A : Subalgebra k K) [IsFractionRing A K] (x : K) :
    ∃ y ∈ A, y ≠ 0 ∧ x * y ∈ A := by
  obtain ⟨⟨n,d⟩,e⟩ := IsLocalization.surj (nonZeroDivisors A) x
  refine ⟨algebraMap A K (d : A), d.val.property, (IsLocalization.map_units K d).ne_zero, ?_⟩
  change x * algebraMap A K (d : A) = n at e
  rw [e]
  exact n.property

lemma contracts_of_frac [IsFractionRing A K]
    (h : ∀ j (x : K), x ∈ A → m (σ.taylor j x) + ↑(j • c) ≤ m x) :
    σ.Contracts m c := by
  intro j x
  obtain ⟨y,hy,h0,hxy⟩ := exists_denominator A x
  exact σ.taylor_le_of_mul h0 (fun i => h i _ hxy) (fun i => h i _ hy) j

lemma strict_of_frac [IsFractionRing A K]
    (h : ∀ j, 0 < j → ∀ x, x ∈ A → x ≠ 0 → m (σ.taylor j x) + ↑(j • c) < m x) :
    σ.StrictlyContracts m c := by
  intro j hj x hx
  obtain ⟨y,hy,h0,hxy⟩ := exists_denominator A x
  exact σ.taylor_lt_of_mul hx h0 (fun i hi => h i hi _ hxy (mul_ne_zero hx h0))
    (fun i hi => h i hi _ hy h0) hj

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
