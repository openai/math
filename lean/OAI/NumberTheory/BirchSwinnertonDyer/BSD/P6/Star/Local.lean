module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import Mathlib.NumberTheory.Padics.ProperSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
import Mathlib.Data.ZMod.Basic

/-!
# Odd multiplication at the prime two

`bijective_two`: for any positive d, `E d` over ℚ₂ has bijective
multiplication by n odd (ingredient for calibration). Proof:

* Whenever 2P≠0, |x(2P)| > |x(P)|. Indeed
  x(2P)/x(P) = (1+z²)² / (4(1−z²)), z=d/x(P).
  Immediate if |z|≠1; otherwise z reduces to 1 modulo two,
  so 1−z² is divisible by four, hence |1+z²|=1/2.
* Take k>0 such that 2^k ≡ 1 mod n. Thus on n-torsion we
  must have P=0.
* Each coset of n-times-points is compact and stable under
  2^k, so if it missed 0, taking P there with |x| maximal
  yields a contradiction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open scoped Analytic
open IsUltrametricDist

private theorem near_one {z : ℚ_[2]} (h : ‖z‖ = 1) : ‖1-z‖ ≤ 1/2 := by
  let a : ℤ_[2] := ⟨z,h.le⟩
  have hr : a.zmodRepr ≠ 0 :=
    a.norm_natCast_zmodRepr_eq_one_iff_ne.mp (PadicInt.norm_natCast_zmodRepr_eq_one_iff.mpr h)
  have ha : a.zmodRepr = 1 := by have := a.zmodRepr_lt_p; omega
  have hz : ‖z-1‖ < 1 := by change ‖a-1‖ < 1; simpa [ha] using a.norm_sub_zmodRepr_lt_one
  rw [norm_sub_rev]
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z-1) (-1)).mpr (by simpa)
  norm_num [one_div] at *; exact this

private theorem gap (z : ℚ_[2]) : ‖2^2 * (1-z^2)‖ < ‖(1+z^2)^2‖ := by
  have hn : ‖(2:ℚ_[2])‖ = 1/2 := by simpa [Nat.cast_ofNat, one_div] using Padic.norm_p (p:=2)
  rw [norm_mul, norm_pow, hn, norm_pow]
  by_cases h : ‖(1:ℚ_[2])‖ = ‖z^2‖
  · rw [norm_one, norm_pow] at h
    have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    have hz' : ‖-z‖ = 1 := by simpa
    have e : ‖1-z^2‖ < 1/2 := by
      rw [show 1-z^2=(1-z)*(1- -z) by ring, norm_mul]
      nlinarith [near_one hz, near_one hz', norm_nonneg (1-z)]
    rw [show 1+z^2 = 2 + -(1-z^2) by ring, norm_add_eq_max_of_norm_ne_norm,
      norm_neg, hn, max_eq_left e.le]
    · linarith
    · simpa only [norm_neg, hn] using e.ne'
  · have hx := norm_add_le_max 1 (-z^2)
    rw [norm_neg, ← sub_eq_add_neg] at hx
    rw [norm_add_eq_max_of_norm_ne_norm h]
    nlinarith [show 1 ≤ max ‖(1:ℚ_[2])‖ ‖z^2‖ by simp]

variable {d : ℕ} [NeZero d]

private theorem norm_lt {P : (E d).pts ℚ_[2]} (h : P + P ≠ 0) : ‖x P‖ < ‖x (P+P)‖ := by
  let z := d / x P
  have hy := mt (dup_zero_E P).mpr h
  have hx := x_ne_of_y hy
  have e : x (P+P) * (2^2 * (1-z^2)) = x P * (1+z^2)^2 := by
    rw [x_dup]
    unfold z
    field_simp
    rw [eqnE]; ring
  by_contra! he
  exact (mul_lt_mul_of_pos_left (gap z) (norm_pos_iff.mpr hx)).not_ge
    (by rw [← norm_mul, ← e, norm_mul]; gcongr)

private theorem pow_lt {P : (E d).pts ℚ_[2]} {k : ℕ} (hk : 0 < k)
    (h : (2^k : ℕ) • P ≠ 0) : ‖x P‖ < ‖x ((2^k : ℕ) • P)‖ := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_smul, two_smul] at *
    rcases k.eq_zero_or_pos with rfl | kp
    · simpa using norm_lt h
    · exact lt_trans (ih kp (by intro e; simp [e] at h)) (norm_lt h)

private theorem coset (P : (E d).pts ℚ_[2]) (a k : ℕ) (hk : 0 < k)
    (Q : (E d).pts ℚ_[2]) (h : (2^k : ℕ) • P = P + a • Q) :
    ∃ T, a • T = P := by
  by_contra! hT
  have ne (T) : P + a • T ≠ 0 := by
    intro e
    exact hT (-T) (by rw [smul_neg, add_eq_zero_iff_eq_neg.mp e])
  let f (T) := ‖x (P + a • T)‖
  have cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun T =>
      ((continuousAt_x (ne T)).comp (f := fun T => P + a • T) (by fun_prop)).norm
  obtain ⟨T, -, max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cont.continuousOn
  have e : (2^k:ℕ) • (P + a • T) = P + a • (Q + (2^k:ℕ) • T) := by
    rw [smul_add, h, smul_comm _ a, smul_add, add_assoc]
  have lt := pow_lt hk (P := P + a • T) (by rw [e]; exact ne _)
  rw [e] at lt
  exact lt.not_ge (max (Set.mem_univ _))

/-- Invertibility of odd multiplication on dyadic points. -/
theorem bijective_two (d : ℕ) [NeZero d] (p : ℕ) (hp : Odd p) :
    Function.Bijective (fun P : (E d).pts ℚ_[2] => p • P) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  let u := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr hp)
  let k := orderOf u
  have hk : 0 < k := orderOf_pos _
  have hu : 1 ≡ 2^k [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa [u,k,-pow_orderOf_eq_one] using congr_arg Units.val (pow_orderOf_eq_one u).symm
  obtain ⟨m,hm⟩ := hu.dvd
  have e (P : (E d).pts ℚ_[2]) : (2^k : ℕ) • P = P + p • m • P := by
    rw [← natCast_zsmul P, sub_eq_iff_eq_add'.mp hm]
    simp [add_smul,mul_smul]
  refine ⟨fun P Q h => sub_eq_zero.mp ?_, fun P => coset P p k hk _ (e P)⟩
  dsimp only at h
  have period := e (P-Q)
  rw [smul_comm p m, smul_sub p, h, sub_self, smul_zero, add_zero] at period
  obtain ⟨T,hT⟩ := coset (P-Q) 0 k hk 0 (by rw [period, zero_smul, add_zero])
  rw [← hT, zero_smul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
