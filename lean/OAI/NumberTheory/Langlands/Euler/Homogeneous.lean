module

public import OAI.NumberTheory.Langlands.Euler.Degree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Langlands.Euler.Taylor
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Homogeneous calculations on Euler polynomials

Interaction of symbol action and grading. Radial coefficients extract homogeneous
components. Translation preserves top components.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ τ : Type*} {d n : ℕ}

section Semiring
variable [CommSemiring k] {p A : MvPolynomial σ k}

@[elab_as_elim]
lemma multiIndex_induction {P : (σ →₀ ℕ) → Prop} (m : σ →₀ ℕ) (zero : P 0)
    (succ : ∀ i m, P m → P (Finsupp.single i 1 + m)) : P m := by
  induction m using Finsupp.induction with
  | zero => exact zero
  | single_add i b m _ hb ih =>
    clear hb
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [add_comm b, Finsupp.single_add, add_assoc]
      exact succ i _ ihb

lemma support_diff_monomial {m s : σ →₀ ℕ} {c : k}
    (h : m ∈ (diff (monomial s c) p).support) :
    m + s ∈ p.support := by
  induction s using multiIndex_induction generalizing m with
  | zero =>
    change m ∈ (diff (C c) p).support at h
    rw [diff_C, mem_support_iff, coeff_smul, smul_eq_mul] at h
    rw [add_zero, mem_support_iff]
    exact right_ne_zero_of_mul h
  | succ i s ih =>
    have e : monomial (Finsupp.single i 1 + s) c = X i * monomial s c := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [e, diff_mul, diff_X] at h
    rw [← add_assoc]
    exact ih (support_pderiv h)

lemma support_diff {m : σ →₀ ℕ} (h : m ∈ (diff A p).support) :
    ∃ s ∈ A.support, m + s ∈ p.support := by
  rw [A.as_sum, map_sum, LinearMap.sum_apply, mem_support_iff, coeff_sum] at h
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, hs, support_diff_monomial (mem_support_iff.mpr hne)⟩

lemma degree_support_diff (hA : A.IsHomogeneous d) {m : σ →₀ ℕ}
    (h : m ∈ (diff A p).support) :
    ∃ t ∈ p.support, Finsupp.degree t = Finsupp.degree m + d := by
  obtain ⟨s, hs, hms⟩ := support_diff h
  have hd : Finsupp.degree s = d := (hA.degree_eq_sum_deg_support hs).symm
  exact ⟨_, hms, by rw [map_add, hd]⟩

lemma totalDegree_diff_le_sub (hA : A.IsHomogeneous d) (p : MvPolynomial σ k) :
    (diff A p).totalDegree ≤ p.totalDegree - d := by
  refine Finset.sup_le fun m h ↦ ?_
  obtain ⟨t, ht, hd⟩ := degree_support_diff hA h
  exact Nat.le_sub_of_add_le (hd.ge.trans (le_totalDegree ht))

lemma diff_eq_zero_of_lt (hA : A.IsHomogeneous d) (hp : p.totalDegree < d) :
    diff A p = 0 := by
  ext m
  change (diff A p).coeff m = 0
  by_contra h
  obtain ⟨t, ht, hd⟩ := degree_support_diff hA (mem_support_iff.mpr h)
  exact hp.not_ge (le_trans (Nat.le_add_left ..) (hd.ge.trans (le_totalDegree ht)))

lemma isHomogeneous_diff (hA : A.IsHomogeneous d) (hp : p.IsHomogeneous n) :
    (diff A p).IsHomogeneous (n - d) := by
  intro m h
  obtain ⟨t, ht, hd⟩ := degree_support_diff hA (mem_support_iff.mpr h)
  have hn : n = Finsupp.degree t := hp.degree_eq_sum_deg_support ht
  rw [hn, hd, Nat.add_sub_cancel, Finsupp.degree_eq_weight_one]
  rfl

lemma isHomogeneous_dir [Finite σ] (v : σ → k) :
    (dir v).IsHomogeneous 1 := by
  let := Fintype.ofFinite σ
  rw [dir_apply]
  refine IsHomogeneous.sum _ _ _ (fun i _ ↦ ?_)
  rw [← C_mul']
  exact (isHomogeneous_X k i).C_mul _

lemma isHomogeneous_dir_pow [Finite σ] (v : σ → k) (n : ℕ) :
    (dir v ^ n).IsHomogeneous n := by
  simpa using (isHomogeneous_dir v).pow n

lemma isHomogeneous_pushDir [Finite τ] (L : (σ → k) →ₗ[k] (τ → k))
    (hp : p.IsHomogeneous n) :
    (pushDir L p).IsHomogeneous n := by
  unfold pushDir
  nth_rw 1 [← one_mul n]
  exact hp.aeval _ fun _ ↦ isHomogeneous_dir _

lemma isHomogeneous_pull [Finite τ] (L : (τ → k) →ₗ[k] (σ → k))
    (hp : p.IsHomogeneous n) :
    (pull 0 L p).IsHomogeneous n := by
  unfold pull
  nth_rw 1 [← one_mul n]
  refine hp.aeval _ fun i ↦ ?_
  simpa only [Pi.zero_apply, map_zero, zero_add] using isHomogeneous_dir _

lemma homogeneousComponent_diff (hA : A.IsHomogeneous d) (p : MvPolynomial σ k) (n : ℕ) :
    homogeneousComponent n (diff A p) = diff A (homogeneousComponent (n + d) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial m c =>
    have hp := isHomogeneous_monomial (d := m) c rfl
    rw [homogeneousComponent_of_mem (isHomogeneous_diff hA hp),
      homogeneousComponent_of_mem hp]
    obtain hd | hd := le_or_gt d (Finsupp.degree m)
    · split_ifs <;> first | rfl | exact (map_zero _).symm | omega
    · split_ifs <;> simp [diff_eq_zero_of_lt hA (hp.totalDegree_le.trans_lt hd)]

lemma line_zero_monomial (v : σ → k) (m : σ →₀ ℕ) (c : k) :
    line 0 v (monomial m c) =
      Polynomial.C (eval v (monomial m c)) * Polynomial.X ^ Finsupp.degree m := by
  induction m using multiIndex_induction with
  | zero => rw [show monomial 0 c = (C c : MvPolynomial σ k) from rfl]; simp
  | succ i m ih =>
    have e : monomial (Finsupp.single i 1 + m) c = X i * monomial m c := by
      rw [X, monomial_mul_monomial, one_mul]
    rw [e, map_mul, line_X, Pi.zero_apply, map_zero, zero_add, ih, map_mul, eval_X, map_mul,
      map_add, Finsupp.degree_single, pow_add, pow_one]
    ac_rfl

lemma coeff_line_zero (v : σ → k) (p : MvPolynomial σ k) (n : ℕ) :
    (line 0 v p).coeff n = eval v (homogeneousComponent n p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]
  | monomial m c =>
    rw [line_zero_monomial, Polynomial.coeff_C_mul_X_pow,
      homogeneousComponent_of_mem (isHomogeneous_monomial (d := m) c rfl)]
    split_ifs <;> simp

lemma line_homogeneous (v : σ → k) (hp : p.IsHomogeneous n) :
    line 0 v p = Polynomial.C (eval v p) * Polynomial.X ^ n := by
  ext m
  rw [coeff_line_zero, homogeneousComponent_of_mem hp, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> simp

lemma eval_homogeneous (v : σ → k) (hp : p.IsHomogeneous n) (c : k) :
    eval (c • v) p = c ^ n * eval v p := by
  rw [← zero_add (c • v), ← eval_line, line_homogeneous v hp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

lemma coeff_line_component (x v : σ → k) (p : MvPolynomial σ k) (n : ℕ) :
    (line x v p).coeff n = eval v (homogeneousComponent n (shiftBy x p)) := by
  rw [← coeff_line_zero]
  have : line x v = (line 0 v).comp (shiftBy x) := by
    ext i : 1
    simp
  rw [this, AlgHom.comp_apply]

lemma component_top_ne (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨m, hm, hd⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    Finsupp.degree
  change p.totalDegree = Finsupp.degree m at hd
  intro h
  have hc := congrArg (AddMonoidAlgebra.coeff · m) h
  rw [coeff_homogeneousComponent, ite_eq_left hd.symm] at hc
  exact (mem_support_iff.mp hm) hc

end Semiring

variable [Field k] [CharZero k] [Finite σ] {p : MvPolynomial σ k}

lemma component_shift_top (x : σ → k) (hp : p.totalDegree ≤ n) :
    homogeneousComponent n (shiftBy x p) = homogeneousComponent n p := by
  rw [shiftBy_eq_sum x hp, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have hni : p.totalDegree < n + i := by omega
    rw [map_smul, homogeneousComponent_diff (isHomogeneous_dir_pow x i),
      homogeneousComponent_eq_zero _ _ hni, map_zero, smul_zero]
  · simp

lemma coeff_line_top (x v : σ → k) (hp : p.totalDegree ≤ n) :
    (line x v p).coeff n = eval v (homogeneousComponent n p) := by
  rw [coeff_line_component, component_shift_top x hp]

lemma component_pull_top [Finite τ] (x : σ → k) (L : (τ → k) →ₗ[k] (σ → k))
    (hp : p.totalDegree ≤ n) :
    homogeneousComponent n (pull x L p) = pull 0 L (homogeneousComponent n p) := by
  apply MvPolynomial.funext
  intro v
  have e : line 0 v (pull x L p) = line x (L v) p := by
    apply Polynomial.funext
    intro t
    rw [eval_line, eval_line, eval_pull, zero_add, map_smul]
  rw [eval_pull, zero_add, ← coeff_line_zero, e, coeff_line_top x _ hp]


end OAI.NumberTheory.Langlands.Euler
