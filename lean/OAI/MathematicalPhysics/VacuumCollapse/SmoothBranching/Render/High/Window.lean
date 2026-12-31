module

public import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Finite-frequency expansion of sequences, with slowly varying coefficients

Elementary lemma for assembling a low-frequency solver from unit-twist
solutions in the echo variable. For bounded sequences, use **moving**
windowed discrete Fourier coefficients: total variation of the Fourier
packet (in ℓ¹ in the modes) from one echo to the next is arbitrarily
small. Reconstruction is exact on a desired width independently of
how long the Fourier transform has to be.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-- A finite list of twists together with linear readings on the sequence at
each window position. The phase reference for all readings is at position 0. -/
public structure Window (width : ℕ) (η : ℝ) where
  N : ℕ
  z : Fin N → Circle
  a : Fin N → ℤ → (ℤ → ℝ) →ₗ[ℝ] ℂ
  recover (f) (n i : ℤ) (h : |i - n| ≤ width) :
    ∑ k, (z k : ℂ) ^ i * a k n f = (f i : ℂ)
  shift (k n t f) :
    a k n (fun i => f (i + t)) = (z k : ℂ) ^ t * a k (n + t) f
  cont (k n) : Continuous (a k n)
  K : ℝ
  K_pos : 0 < K
  bound (f) (h : ∀ i, |f i| ≤ 1) (n) : ∑ k, ‖a k n f‖ ≤ K
  slow (f) (h : ∀ i, |f i| ≤ 1) (m n) : ∑ k, ‖a k m f - a k n f‖ ≤ η * |(m : ℝ) - n|

namespace Window
open scoped RealArith

open Finset
open scoped ComplexConjugate

/-- Character sum condition. -/
def Basis {N : ℕ} (z : Fin N → Circle) : Prop :=
  ∀ t : ℤ, |t| < N → ∑ k, (z k : ℂ) ^ t = if t = 0 then (N : ℂ) else (0 : ℂ)

lemma exists_basis {N : ℕ} (h : 0 < N) : ∃ z : Fin N → Circle, Basis z := by
  obtain ⟨r, hr⟩ : ∃ r : ℂ, IsPrimitiveRoot r N :=
    ⟨_, Complex.isPrimitiveRoot_exp N h.ne'⟩
  let s : Circle := ⟨r, mem_sphere_zero_iff_norm.mpr (hr.norm'_eq_one h.ne')⟩
  refine ⟨fun k => s ^ k.val, fun t ht => ?_⟩
  split
  · subst t; simp
  · rename_i hn
    have hc (i : ℕ) : (r ^ i) ^ t = (r ^ t) ^ i := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hd : r ^ t ≠ 1 := by
      intro he
      have hdiv := (hr.zpow_eq_one_iff_dvd t).mp he
      refine ht.not_ge (Int.le_of_dvd (abs_pos.mpr hn) ?_)
      rcases abs_choice t with ht | ht <;> simpa [ht]
    simp only [Circle.coe_pow, show (s : ℂ) = r from rfl, hc]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hd, ← hc, hr.pow_eq_one, one_zpow,
      sub_self, zero_div]

variable {N : ℕ} (z : Fin N → Circle)

/-- Fourier coefficient on the block [n,n+N). -/
def b (k : Fin N) (n : ℤ) : (ℤ → ℝ) →ₗ[ℝ] ℂ where
  toFun f := (N : ℂ)⁻¹ * ∑ i : Fin N, (z k : ℂ) ^ (-(n + i.val)) * (f (n+i.val) : ℂ)
  map_add' _ _ := by simp only [Pi.add_apply, Complex.ofReal_add, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    simp only [mul_left_comm _ (r : ℂ), ← mul_sum]

lemma b_apply (k n f) : b z k n f =
    (N : ℂ)⁻¹ * ∑ i : Fin N, (z k : ℂ) ^ (-(n + i.val)) * (f (n+i.val) : ℂ) := rfl

lemma b_cont (k n) : Continuous (b z k n) :=
  (continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _))))

lemma b_shift (k n t f) : b z k n (fun i => f (i+t)) = (z k : ℂ) ^ t * b z k (n+t) f := by
  rw [b_apply, b_apply, mul_left_comm ((z k : ℂ)^t)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← zpow_add₀ (z k).coe_ne_zero, add_right_comm n t, neg_add_rev _ t,
    add_neg_cancel_left]

variable {z}

lemma b_recover (hz : Basis z) (f) (n : ℤ) (i : Fin N) :
    ∑ k, (z k : ℂ) ^ (n + i.val) * b z k n f = f (n+i.val) := by
  simp only [b_apply, mul_left_comm _ (N : ℂ)⁻¹, ← mul_sum]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  rw [inv_mul_eq_iff_eq_mul₀ hN]
  simp only [mul_sum, ← mul_assoc, ← zpow_add₀ (Circle.coe_ne_zero _)]
  rw [sum_comm, sum_eq_single i]
  · simp
  · intro j _ hj
    rw [← sum_mul, hz _ (abs_lt.mpr (by omega)), ite_eq_right (by omega), zero_mul]
  · simp

lemma b_parseval (hz : Basis z) (f : ℤ → ℝ) (n : ℤ) :
    ∑ k, ‖b z k n f‖ ^ 2 = (N : ℝ)⁻¹ * ∑ i : Fin N, (f (n+i.val)) ^ 2 := by
  have hf k : conj (b z k n f) =
      (N : ℂ)⁻¹ * ∑ i : Fin N, (z k : ℂ) ^ (n+i.val) * (f (n+i.val) : ℂ) := by
    rw [b_apply, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, Complex.conj_ofReal, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg,
      inv_inv]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [hf, mul_assoc (N : ℂ)⁻¹, ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_right_comm _ (Complex.ofReal (f _)), ← sum_mul, b_recover hz, ← sq]

lemma b_bound (hN : 0 < N) (hz : Basis z)
    (f : ℤ → ℝ) (h : ∀ i, |f i| ≤ 1) (n : ℤ) :
    ∑ k, ‖b z k n f‖ ≤ Real.sqrt N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply Real.le_sqrt_of_sq_le
  have hp := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun k => ‖b z k n f‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, b_parseval hz, mul_inv_cancel_left₀ hn.ne'] at hp
  refine hp.trans ?_
  simpa using (sum_le_sum (s := univ) fun i (_ : i ∈ (univ : Finset (Fin N))) =>
    sq_le_sq' (abs_le.mp (h (n+i.val))).1 (abs_le.mp (h (n+i.val))).2)

variable (z)

/-- Coefficients averaged over `L` overlapping blocks, starting the first
block `2L` places before the window position. -/
def avg (L : ℕ) (k : Fin N) (n : ℤ) : (ℤ → ℝ) →ₗ[ℝ] ℂ :=
  (L : ℂ)⁻¹ • ∑ r ∈ range L, b z k (n - 2 * L + r)

lemma avg_apply (L k n f) :
    avg z L k n f = (L : ℂ)⁻¹ * ∑ r ∈ range L, b z k (n - 2 * L + r) f := by
  rw [avg, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]

lemma avg_shift (L k n t f) :
    avg z L k n (fun i => f (i+t)) = (z k : ℂ)^t * avg z L k (n+t) f := by
  simp only [avg_apply, b_shift, ← mul_sum]
  rw [mul_left_comm]
  simp only [add_sub_right_comm n t, add_right_comm _ t]

lemma avg_cont (L k n) : Continuous (avg z L k n) := by
  change Continuous (fun f => _)
  simp only [avg_apply]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ => b_cont ..)

variable {z} {L : ℕ}

lemma avg_recover (hz : Basis z) (hl : 0 < L) (hn : N = 4 * L)
    (f : ℤ → ℝ) (n i : ℤ) (hi : |i - n| ≤ L) :
    ∑ k, (z k : ℂ)^i * avg z L k n f = f i := by
  simp only [avg_apply, mul_left_comm _ (L : ℂ)⁻¹, ← mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast hl.ne' : (L : ℂ) ≠ 0)]
  simp only [mul_sum]
  rw [sum_comm]
  suffices ∀ r ∈ range L, ∑ k, (z k : ℂ)^i * b z k (n-2*L+r) f = f i by
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  intro r hr
  rw [mem_range] at hr
  rw [abs_le] at hi
  obtain ⟨j,hj⟩ : ∃ j : Fin N, i = n-2*L+r+j.val :=
    ⟨⟨(i - (n-2*L+r)).toNat, by omega⟩, by dsimp; omega⟩
  rw [hj]
  exact b_recover hz _ _ _

lemma avg_bound (hz : Basis z) (hl : 0 < L) (hn : 0 < N)
    (f : ℤ → ℝ) (h : ∀ i, |f i| ≤ 1) (n : ℤ) :
    ∑ k, ‖avg z L k n f‖ ≤ Real.sqrt N := by
  simp only [avg_apply, norm_mul, norm_inv, Complex.norm_natCast, ← mul_sum]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (L : ℝ))]
  refine (sum_le_sum fun k _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun r _ => b_bound hn hz f h _).trans (by simp)

lemma avg_succ (k : Fin N) (n : ℤ) (f : ℤ → ℝ) :
    avg z L k (n+1) f - avg z L k n f =
    (L : ℂ)⁻¹ * (b z k (n-2*L+L) f - b z k (n-2*L) f) := by
  rw [avg_apply, avg_apply, ← mul_sub, ← sum_sub_distrib]
  congr 1
  rw [add_sub_right_comm n]
  simp only [add_assoc]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_comm _ (1 : ℤ)] using
    sum_range_sub (fun r => b z k (n-2*L+r) f) L

lemma telescoping {f : Fin N → ℤ → ℂ} {η : ℝ}
    (h : ∀ n, ∑ k, ‖f k (n+1) - f k n‖ ≤ η)
    (m n : ℤ) : ∑ k, ‖f k m - f k n‖ ≤ η * |(m : ℝ) - n| := by
  wlog hl : n ≤ m generalizing m n
  · simpa only [norm_sub_rev _ (f _ m), abs_sub_comm (n : ℝ)] using
      this n m (le_of_not_ge hl)
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, m = n + i := ⟨(m-n).toNat, by omega⟩
  rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, Nat.abs_cast, mul_comm]
  have hf k : ‖f k (n + i) - f k n‖ ≤ ∑ j ∈ range i, ‖f k (n+j+1) - f k (n+j)‖ := by
    have he := sum_range_sub (fun j => f k (n+j)) i
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at he
    rw [← he]
    exact norm_sum_le _ _
  refine (sum_le_sum fun k _ => hf k).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun j _ => h _).trans (by simp)

lemma avg_slow (hz : Basis z) (hl : 0 < L) (hn : 0 < N)
    {η : ℝ} (he : 2 * Real.sqrt N ≤ L * η)
    (f : ℤ → ℝ) (h : ∀ i, |f i| ≤ 1) (m n : ℤ) :
    ∑ k, ‖avg z L k m f - avg z L k n f‖ ≤ η * |(m : ℝ) - n| := by
  refine telescoping (f := fun k n => avg z L k n f) (fun i => ?_) m n
  simp only [avg_succ, norm_mul, norm_inv, Complex.norm_natCast, ← mul_sum]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (L : ℝ))]
  refine (sum_le_sum fun k _ => norm_sub_le ..).trans (le_trans ?_ he)
  rw [sum_add_distrib, two_mul (Real.sqrt _)]
  exact add_le_add (b_bound hn hz f h _) (b_bound hn hz f h _)

/-- Existence with any width and slowness target. -/
public lemma exists_window (width : ℕ) {η : ℝ} (hη : 0 < η) :
    Nonempty (Window width η) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (16 / η^2)
  let L := b + width + 1
  have hl : 0 < L := Nat.succ_pos _
  let N := 4 * L
  have hn : 0 < N := Nat.mul_pos (by decide) hl
  have he : 2 * Real.sqrt N ≤ L * η := by
    have h : (16 : ℝ) ≤ L * η^2 :=
      (div_le_iff₀ (by positivity)).mp (hb.le.trans (by exact_mod_cast show b ≤ L by omega))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]
    rarith [h * (show 0 ≤ (L : ℝ) by positivity)]
  obtain ⟨z,hz⟩ := exists_basis hn
  exact ⟨{
    N := N
    z := z
    a := avg z L
    recover := fun f n i hi => avg_recover hz hl rfl f n i (hi.trans (by omega))
    shift := avg_shift z L
    cont := avg_cont z L
    K := Real.sqrt N
    K_pos := by positivity
    bound := avg_bound hz hl hn
    slow := avg_slow hz hl hn he
  }⟩

end Window

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
