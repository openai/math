module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Series
public import OAI.ArithmeticGeometry.Langlands.PadicBanachLog
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Binomial series

For X in a p-adic Banach algebra, we evaluate the series with coefficients
binom(X, n) at small scalars z. We show the logarithm is log(1+z) • X by
Vandermonde and passage to the limit.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Filter Topology IsUltrametricDist

section Algebra
variable (p : ℕ) [Fact p.Prime] {A : Type*} [Ring A] [Algebra ℚ_[p] A]

/-- Binomial coefficients via recursion, to avoid extra instances downstream. -/
def bin (x : A) : ℕ → A
  | 0 => 1
  | n+1 => ((n+1 : ℕ) : ℚ_[p])⁻¹ • (bin x n * (x - n))

lemma bin_eq [BinomialRing A] (x : A) (n : ℕ) : bin p x n = Ring.choose x n := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    have h := Ring.choose_smul_choose x (Nat.le_succ n)
    rw [bin, ih, inv_smul_eq_iff₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
      Nat.cast_smul_eq_nsmul]
    simpa using h.symm

open scoped NNRat in
lemma bin_add {x y : A} (h : Commute x y) :
    bin p (x+y) = cauchy (bin p x) (bin p y) := by
  let := Module.compHom A (algebraMap ℚ≥0 ℚ_[p])
  funext n
  simp only [cauchy, bin_eq]
  exact Ring.add_choose_eq n h

lemma bin_one (x : A) : bin p x 1 = x := by
  simp [bin]

end Algebra

namespace Bin

open RingTheory.Langlands

variable (p : ℕ) [Fact p.Prime] {A : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A]

def bound (x : A) : ℝ := max 1 (max ‖(1 : A)‖ ‖x‖)
def rad (x : A) : ℝ := pExpRadius p / bound x

omit [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] in
lemma bound_pos (x : A) : 0 < bound x := by unfold bound; positivity

omit [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A] in
lemma rad_pos (x : A) : 0 < rad p x :=
  div_pos (pExpRadius_pos p) (bound_pos x)

lemma norm_coeff {x y : A} (hy : ‖y‖ ≤ ‖x‖) (n : ℕ) :
    ‖bin p y (n+1)‖ ≤ ‖y‖ * (rad p x)⁻¹ ^ n := by
  have h : ‖bin p y (n+1)‖ ≤ ‖((n+1).factorial : ℚ_[p])⁻¹‖ * ‖y‖ * bound x ^ n := by
    induction n with
    | zero => simp [bin_one]
    | succ n ih =>
      have hsub : ‖y - ↑(n+1 : ℕ)‖ ≤ bound x := by
        rw [sub_eq_add_neg]
        refine (norm_add_le_max _ _).trans (max_le
          (hy.trans (le_max_of_le_right (le_max_right ..))) ?_)
        rw [norm_neg, ← nsmul_one]
        exact (IsUltrametricDist.norm_nsmul_le _ _).trans
          (le_max_of_le_right (le_max_left ..))
      have hb := bound_pos x
      rw [bin, norm_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv, norm_mul (_ : ℚ_[p]),
        pow_succ,
        mul_assoc, mul_assoc]
      gcongr
      rw [← mul_assoc, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hsub (norm_nonneg _) (by positivity))
  refine h.trans ?_
  rw [rad, div_eq_mul_inv, mul_inv, inv_inv, mul_pow, ← mul_assoc, mul_comm _ ‖y‖]
  have hb := bound_pos x
  gcongr
  exact pExpRadius_factorial p n

lemma control_le {x y : A} (hy : ‖y‖ ≤ ‖x‖) :
    Controlled (rad p x) (bin p y) := by
  have hr := rad_pos p x
  apply Controlled.of_bound hr (C := max ‖(1 : A)‖ (‖y‖ * rad p x))
  intro n
  cases n with
  | zero => simp [bin]
  | succ n =>
    apply le_max_of_le_right
    refine (mul_le_mul_of_nonneg_right (norm_coeff p hy n) (pow_nonneg hr.le _)).trans ?_
    rw [pow_succ, inv_pow]
    field_simp
    exact le_rfl

lemma control (x : A) : Controlled (rad p x) (bin p x) :=
  control_le p le_rfl

private def lead (n : ℕ) : ℚ_[p] := (-1)^n / ↑(n+1 : ℕ)

omit [IsUltrametricDist A] in
private lemma slope (x : A) (n : ℕ) :
    Tendsto (fun k ↦ (↑(p^k : ℕ) : ℚ_[p])⁻¹ • bin p ((p^k : ℕ) • x) (n+1))
      atTop (𝓝 (lead p n • x)) := by
  have ne (n : ℕ) : (↑(n+1 : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  induction n with
  | zero =>
    apply tendsto_const_nhds.congr
    intro k
    rw [bin_one, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀]
    · simp [lead]
    · exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  | succ n ih =>
    have ht : Tendsto (fun k : ℕ ↦ (p^k : ℕ) • x) atTop (𝓝 0) := by
      simpa only [Nat.cast_smul_eq_nsmul, zero_smul] using
        (p_pow_tendsto p).smul (tendsto_const_nhds (x := x))
    let d := (↑(n+1+1 : ℕ) : ℚ_[p])⁻¹
    have h := (ih.mul (ht.sub_const (↑(n+1 : ℕ)))).const_smul d
    have e : d • ((lead p n • x) * (0 - ↑(n+1 : ℕ))) = lead p (n+1) • x := by
      rw [zero_sub, mul_neg, ← (Nat.cast_commute ..).eq, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ_[p], ← neg_smul, smul_smul, smul_smul]
      congr 1
      rw [lead, lead, pow_succ]
      dsimp [d]
      field_simp [ne]
    rw [e] at h
    apply h.congr
    intro k
    conv_rhs => rw [bin]
    rw [smul_mul_assoc, smul_comm d]

omit [IsUltrametricDist A] in
lemma start (x : A) : ev (bin p x) (0 : ℚ_[p]) = 1 := by
  simp [bin]

variable [CompleteSpace A]

lemma pow {x : A} {z : ℚ_[p]} (hz : ‖z‖ < rad p x) (n : ℕ) :
    ev (bin p x) z ^ (n+1) = ev (bin p ((n+1 : ℕ) • x)) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_smul (n+1), one_smul, bin_add p ((Commute.refl x).smul_left _)]
    exact ((control_le p (IsUltrametricDist.norm_nsmul_le x _)).ev_mul
      (control p x) hz).symm

lemma slope_series {x : A} {z : ℚ_[p]} (hz : ‖z‖ < rad p x) (hz' : ‖z‖ < 1) :
    Tendsto (fun k ↦ (↑(p^k : ℕ) : ℚ_[p])⁻¹ • (ev (bin p x) z ^ (p^k : ℕ) - 1))
      atTop (𝓝 (pLog (1+z) • x)) := by
  let f (k n : ℕ) :=
    z ^ (n+1) • ((↑(p^k : ℕ) : ℚ_[p])⁻¹ • bin p ((p^k : ℕ) • x) (n+1))
  have ne (k : ℕ) : p^k ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have sums (k : ℕ) : HasSum (f k) ((↑(p^k : ℕ) : ℚ_[p])⁻¹ •
      (ev (bin p x) z ^ (p^k : ℕ) - 1)) := by
    have e : ev (bin p x) z ^ (p^k : ℕ) = ev (bin p ((p^k : ℕ) • x)) z := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne k)
      rw [hm]; exact pow p hz m
    have h := (hasSum_nat_add_iff' 1).mpr
      ((control_le p (IsUltrametricDist.norm_nsmul_le x (p^k))).hasSum hz)
    rw [Finset.sum_range_one, bin, pow_zero, one_smul] at h
    rw [e]
    exact (h.const_smul _).congr_fun (fun _ ↦ smul_comm ..)
  have ht := (hasSum_pLog p (x := 1+z) (by simpa using hz')).smul_const x
  simp only [← fun k ↦ (sums k).tsum_eq, ← ht.tsum_eq]
  have hr := rad_pos p x
  refine tendsto_tsum_of_dominated_convergence ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one hr).mpr hz)).mul_left (‖z‖ * ‖x‖)) (fun n ↦ ?_)
    (Eventually.of_forall fun k n ↦ ?_)
  · rw [show pLogTerm (1+z) n = z ^ (n+1) * lead p n by
      rw [pLogTerm_eq ℚ_[p], sub_add_eq_sub_sub, sub_self, zero_sub, neg_pow,
        smul_eq_mul, pow_succ (-1 : ℚ_[p]), lead]
      ring, ← smul_smul]
    exact (slope p x n).const_smul _
  · dsimp [f]
    rw [norm_smul, norm_pow, norm_smul, norm_inv]
    have h := norm_coeff p (IsUltrametricDist.norm_nsmul_le x (p^k)) n
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Nat.cast_smul_eq_nsmul] at h
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (by positivity)) (by positivity)) ?_
    have hh := norm_ne_zero_iff.mpr ((Nat.cast_ne_zero (R := ℚ_[p])).mpr (ne k))
    rw [← mul_assoc _ (_ * ‖x‖), inv_mul_cancel_left₀ hh]
    rw [pow_succ, div_eq_mul_inv, mul_pow]
    exact le_of_eq (by ring)

theorem formula (x : A) :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ev (bin p x) z = NormedSpace.exp (pLog (1+z) • x) := by
  have hr : ‖(0 : ℚ_[p])‖ < rad p x := by simpa using rad_pos p x
  have ht : Tendsto (fun z : ℚ_[p] ↦ ‖ev (bin p x) z - 1‖) (𝓝 0) (𝓝 0) := by
    simpa [bin] using (((control p x).continuousAt hr).tendsto.sub_const 1).norm
  filter_upwards [ht.eventually (gt_mem_nhds (pExpRadius_pos p)),
      (continuous_norm.tendsto 0).eventually (gt_mem_nhds hr),
      (continuous_norm.tendsto (0 : ℚ_[p])).eventually
        (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))]
    with z (h : ‖ev (bin p x) z - 1‖ < _) hr hz
  rw [← tendsto_nhds_unique (tendsto_pLog p (h.trans (pExpRadius_lt_one p)))
    (slope_series p hr hz), exp_pLog p h]

end Bin
end OAI.ArithmeticGeometry.Langlands.Sen.CC
