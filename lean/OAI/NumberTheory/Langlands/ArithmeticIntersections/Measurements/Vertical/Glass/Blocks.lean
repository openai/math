module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Shatter

/-!
Removing powers in blocks from a polynomial. The block length varies
with scale, exactly compensating the frame-length factor on scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

namespace Blocks

open Classical MvPolynomial

variable {J : Type} [Fintype J] {m : ℕ}

/-- `b` is a tuple of block counts (quotients). -/
def residual (k : ℕ) (b : J → Fin m) (Q : Poly p J) : Poly p J :=
  ∑ e ∈ Q.support.filter (fun e ↦ ∀ j, e j / k = b j),
    monomial (Finsupp.equivFunOnFinite.symm fun j ↦ e j % k) (Q.coeff e)

def expense (q : ℝ) (d : J → ℝ) (b : J → Fin m) : ℝ :=
  ∑ j, ((b j : ℕ) : ℝ) * (q * d j)

def loss (d d' : J → ℝ) : ℝ :=
  ∑ j, |d j - d' j|

theorem rebuild (Q : Poly p J) (k : ℕ) (hk : 0 < k)
    (hm : Q.totalDegree < m * k) :
    Q = ∑ b : J → Fin m, (∏ j, ((X j ^ k) ^ (b j : ℕ))) * residual k b Q := by
  simp only [residual,Finset.mul_sum,Finset.sum_filter,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  refine (as_sum Q).trans (Finset.sum_congr rfl fun e he ↦ ?_)
  have bound j : e j / k < m := (Nat.div_lt_iff_lt_mul hk).mpr
    (lt_of_le_of_lt (degreeOf_le_iff.mp (degreeOf_le_totalDegree Q j) _ he) hm)
  let b j : Fin m := ⟨_,bound j⟩
  rw [Finset.sum_eq_single b,ite_eq_left (fun _ ↦ rfl)]
  · rw [monomial_eq,monomial_eq,mul_left_comm _ (C _)]
    simp only [Finsupp.prod_fintype _ (fun (j : J) n ↦ (X j : Poly p J) ^ n) (by simp), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change _ = (X j ^ k) ^ (e j / k) * X j ^ (e j % k)
    rw [← pow_mul, ← pow_add,Nat.div_add_mod]
  · exact fun b' _ h ↦ ite_eq_right fun g ↦ h (funext fun j ↦ Fin.ext (g j).symm)
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem residual_tame {C : s.ι → Set (Poly p J)} (h : Tame s C) (k : s.ι → ℕ) (m : ℕ) :
    Tame s (fun i ↦ {P | ∃ b : J → Fin m, ∃ Q ∈ C i, P = residual (k i) b Q}) := by
  obtain ⟨n,hn⟩ := h.bound.exists
  apply tame_of_bound n
  filter_upwards [hn] with E hE
  filter_upwards [hE] with i hi
  rintro _ ⟨b,Q,hQ,rfl⟩
  exact bound_sum fun e he ↦
    bound_piece (hi Q hQ) (Finset.mem_filter.mp he).1 (fun _ ↦ Nat.mod_le _ _)

theorem residual_gauss {Q : Poly p J} {d : J → ℝ} {w K : ℝ}
    (h : Gauss d Q (w * K)) (k : ℕ) (hk : 0 < k) (q : ℝ) (hq : (k : ℝ) = q * K)
    (d' : J → ℝ) (b : J → Fin m) :
    Gauss d' (residual k b Q) ((w - expense q d b - q * loss d d') * K) := by
  refine gauss_sum fun e he ↦ gauss_monomial ((h e).mono ?_)
  have bound j : (e j : ℝ) * d j ≤
      ↑(e j % k) * d' j + (b j : ℕ) * (q * d j) * K + q * |d j - d' j| * K := by
    have ee : (k : ℝ) * (b j : ℕ) + ↑(e j % k) = e j := by
      rw [← (Finset.mem_filter.mp he).2 j]
      exact_mod_cast Nat.div_add_mod (e j) k
    have err : (↑(e j % k) : ℝ) * (d j - d' j) ≤ (k : ℝ) * |d j - d' j| :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt _ hk).le) (abs_nonneg _))
    rw [← ee,hq]
    rw [hq] at err
    linarith
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ bound j)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at sum
  rw [← Finset.mul_sum] at sum
  rw [weight_eq_sum,weight_eq_sum]
  change _ - (∑ x, ↑(e x % k) * d' x) ≤ _
  unfold expense loss
  linarith

end Blocks
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
