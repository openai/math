module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.Growth
public import Mathlib.RingTheory.Trace.Basic
import OAI.LinearAlgebra.Determinant.NewtonIdentities

public section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [CharZero k] [IsScalarTower k k[X] A] {I : Type*} [Fintype I]

-- Transfer the degree bound to coefficients of the characteristic polynomial.
private lemma transfer [DecidableEq I] {e : ℕ} (M : Matrix I I k[X])
    (ht : ∀ n : ℕ, (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1)
    {i : ℕ} (hi : i ≤ Fintype.card I) :
    (M.charpoly.coeff i).natDegree ≤ e * (Fintype.card I - i) - 1 := by
  suffices H : ∀ m, (M.charpolyRev.coeff m).natDegree ≤ e * m - 1 by
    simpa [← M.reverse_charpoly, coeff_reverse, M.charpoly_natDegree_eq_dim,
      Nat.sub_sub_self hi] using H (Fintype.card I - i)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [← M.reverse_charpoly, M.charpoly_monic]
    | succ n =>
      have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      rw [← natDegree_mul_C hn, map_natCast, OAI.LinearAlgebra.Determinant.newton, natDegree_neg]
      apply natDegree_sum_le_of_forall_le
      rintro ⟨j, l⟩ hjl
      obtain rfl : j + l = n := Finset.mem_antidiagonal.mp hjl
      refine (natDegree_mul_le_of_le (ih j (by omega)) (ht l)).trans ?_
      rw [Nat.add_assoc, Nat.mul_add e j]
      omega

private lemma DegreeFiltration.power_drop (h : DegreeFiltration V N g)
    (b : Basis I k[X] A) (hb : Fintype.card I = N)
    {d e : ℕ} (hd : d < e) {x : A} (hx : x ∈ V e)
    (hf : Growth V (Algebra.traceForm k[X] A x) d) :
    x ^ N ∈ V (e * N - 1) := by
  classical
  subst N
  let M := Algebra.leftMulMatrix b x
  have ht (n : ℕ) : (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1 := by
    unfold M
    rw [← map_pow, ← Algebra.trace_eq_matrix_trace, pow_succ', ← Algebra.traceForm_apply]
    exact (hf _ _ (h.pow_mem hx n)).trans (by rw [Nat.mul_succ]; omega)
  have ch : aeval x M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← AlgHom.comp_apply, ← aeval_algHom]
    exact M.aeval_self_charpoly
  rw [aeval_eq_sum_range, Finset.sum_range_succ, M.charpoly_monic.coeff_natDegree,
    one_smul, M.charpoly_natDegree_eq_dim] at ch
  rw [eq_neg_of_add_eq_zero_right ch]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  refine h.mono ?_ (h.of_smul (transfer M ht hi.le) (h.pow_mem hx i))
  rw [Nat.mul_sub]
  have := Nat.mul_lt_mul_of_pos_left hi (show 0 < e by omega)
  omega

lemma DegreeFiltration.detect (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    (b : Basis I k[X] A) (hb : Fintype.card I = N) :
    ∀ᶠ d in atTop, ∀ x : A, Growth V (Algebra.traceForm k[X] A x) d → x ∈ V d := by
  obtain ⟨d₀, hr'⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop d₀] with d hd
  intro x hf
  obtain ⟨e, he, hx⟩ := ((eventually_ge_atTop d).and (h.eventually_mem x)).exists
  induction e, he using Nat.le_induction with
  | base => exact hx
  | succ e he ih =>
    exact ih (hr' _ (hd.trans he) x hx (h.power_drop b hb (by omega) hx hf))

end OAI.NumberTheory.ABC.Curve.Hurwitz
