module

public import OAI.NumberTheory.Langlands.ED.Code.Defs

/-!
# Deck phases

Phase laws and elementary consequences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion

variable [Phases]

class PhaseLaws : Prop where
  phase_ne (x y : P) : phase x y ≠ 0
  phase_add_left (x y z : P) : phase (x+y) z = phase x z * phase y z
  phase_add_right (x y z : P) : phase x (y+z) = phase x y * phase x z
  phase_self (x : P) : phase x x = 1
  phase_balanced (c x y : P) : phase (c * x) y = phase x (star c * y)
  delta_sq (x : P) : delta x ^ 2 = 1
  delta_add {x y : P} (hx : Period x) (hy : Period y) :
    delta (x+y) = delta x * delta y * phase x y

export PhaseLaws (phase_ne phase_add_left phase_add_right phase_self phase_balanced delta_sq delta_add)

attribute [simp] phase_self delta_sq

/-- Compatibility of a phase choice and torsion evaluations. -/
class Compatible [Division] [TorsionData] : Prop where
  theta_deck (x : P) {l : P} (hl : Period l) :
    thetaFn (x+l) = delta l * phase l x * thetaFn x

export Compatible (theta_deck)

variable [PhaseLaws]

lemma delta_ne (x : P) : delta x ≠ 0 := by
  intro h
  simpa [h] using delta_sq x

lemma phase_comm_mul (x y : P) : phase x y * phase y x = 1 := by
  rw [← phase_self (x+y), phase_add_left, phase_add_right, phase_add_right]
  simp

lemma phase_swap (x y : P) : phase x y = (phase y x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (phase_comm_mul _ _)

@[simp] lemma phase_zero_left (z : P) : phase 0 z = 1 := by
  apply mul_left_cancel₀ (phase_ne 0 z)
  rw [← phase_add_left, zero_add, mul_one]

def phaseLeft (z : P) : AddChar P K0 :=
  ⟨fun x => phase x z, phase_zero_left z, fun _ _ => phase_add_left ..⟩

@[simp] lemma phase_neg_left (x z : P) : phase (-x) z = (phase x z)⁻¹ :=
  (phaseLeft z).map_neg_eq_inv x

lemma phase_sub_left (x y z : P) : phase (x-y) z = phase x z / phase y z :=
  (phaseLeft z).map_sub_eq_div x y

lemma phase_sum_left {ι : Type*} (s : Finset ι) (x : ι → P) (z : P) :
    phase (∑ i ∈ s, x i) z = ∏ i ∈ s, phase (x i) z := by
  classical
  induction s using Finset.induction_on <;> simp_all [phase_add_left]

lemma phase_nsmul_left (n : ℕ) (x z : P) : phase (n • x) z = phase x z ^ n :=
  (phaseLeft z).map_nsmul_eq_pow n x

lemma phase_zsmul_left (n : ℤ) (x z : P) : phase (n • x) z = phase x z ^ n :=
  (phaseLeft z).map_zsmul_eq_zpow n x

@[simp] lemma phase_zero_right (z : P) : phase z 0 = 1 := by
  apply mul_left_cancel₀ (phase_ne z 0)
  rw [← phase_add_right, zero_add, mul_one]

def phaseRight (z : P) : AddChar P K0 :=
  ⟨fun x => phase z x, phase_zero_right z, fun _ _ => phase_add_right ..⟩

@[simp] lemma phase_neg_right (x z : P) : phase z (-x) = (phase z x)⁻¹ :=
  (phaseRight z).map_neg_eq_inv x

lemma phase_sub_right (x y z : P) : phase z (x-y) = phase z x / phase z y :=
  (phaseRight z).map_sub_eq_div x y

lemma phase_sum_right {ι : Type*} (s : Finset ι) (x : ι → P) (z : P) :
    phase z (∑ i ∈ s, x i) = ∏ i ∈ s, phase z (x i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [phase_add_right]

lemma phase_nsmul_right (n : ℕ) (x z : P) : phase z (n • x) = phase z x ^ n :=
  (phaseRight z).map_nsmul_eq_pow n x

lemma phase_zsmul_right (n : ℤ) (x z : P) : phase z (n • x) = phase z x ^ n :=
  (phaseRight z).map_zsmul_eq_zpow n x

lemma phase_rat_mul_left (r : ℚ) (x y : P) :
    phase (r * x) y = phase x (r * y) := by
  rw [phase_balanced, star_ratCast]

/-- Neutrality of phases on the same rational direction. -/
lemma phase_rat_mul_self (r : ℚ) (x : P) :
    phase (r * x) x = 1 := by
  have h : (r : P) = ((r/2 : ℚ) : P) + ((r/2 : ℚ) : P) := by push_cast; ring
  rw [h, add_mul, phase_add_left]
  nth_rw 2 [phase_rat_mul_left]
  exact phase_comm_mul _ _

lemma phase_normal (x y : P) : phase x y = phase 1 (star x * y) := by
  simpa only [mul_one] using phase_balanced x 1 y

lemma phase_im (x y : P) :
    phase x y = phase 1 ((star x * y).im * GaussRat.I) := by
  rw [phase_normal x]
  generalize star x * y = z
  have h : phase 1 ((z.re : P) * 1) = 1 := by rw [phase_swap, phase_rat_mul_self, inv_one]
  rw [mul_one] at h
  conv_rhs =>
    rw [← one_mul (phase ..), ← h, ← phase_add_right]
  congr 1
  ext <;> simp

lemma delta_inv (x : P) : (delta x)⁻¹ = delta x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, delta_sq])

@[simp] lemma delta_zero : delta 0 = 1 := by
  have h := delta_add period_zero period_zero
  rw [add_zero, phase_self, ← sq, delta_sq, mul_one] at h
  exact h

lemma delta_neg {x : P} (hx : Period x) : delta (-x) = delta x := by
  rw [← delta_inv x]
  apply eq_inv_of_mul_eq_one_left
  simpa using (delta_add hx.neg hx).symm

lemma delta_nsmul {x : P} (hx : Period x) (n : ℕ) : delta (n • x) = delta x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, delta_add (hx.nsmul n) hx, phase_nsmul_left, phase_self, one_pow,
      mul_one, ih, pow_succ]

lemma delta_zsmul {x : P} (hx : Period x) (n : ℤ) : delta (n • x) = delta x ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨n,rfl|rfl⟩
  · rw [natCast_zsmul, zpow_natCast]; exact delta_nsmul hx n
  · rw [neg_smul, natCast_zsmul, delta_neg (hx.nsmul n), delta_nsmul hx, zpow_neg, zpow_natCast,
      ← inv_pow, delta_inv]

lemma delta_zpow_sq (x : P) (n : ℤ) : delta x ^ (n^2) = delta x ^ n := by
  obtain ⟨m,hm⟩ : ∃ m, n ^ 2 - n = 2 * m := by
    rcases Int.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact ⟨2*k^2-k, by ring⟩
    · exact ⟨2*k^2+k, by ring⟩
  rw [sub_eq_iff_eq_add.mp hm, zpow_add₀ (delta_ne _), zpow_mul]
  rw [show delta x ^ (2:ℤ) = 1 by rw [zpow_ofNat, delta_sq], one_zpow, one_mul]

lemma phase_period_sq {x y : P} (hx : Period x) (hy : Period y) :
    phase x y ^ 2 = 1 := by
  have h := delta_sq (x+y)
  rwa [delta_add hx hy, mul_pow, mul_pow, delta_sq, delta_sq, one_mul, one_mul] at h

lemma phase_period_symm {x y : P} (hx : Period x) (hy : Period y) :
    phase x y = phase y x := by
  apply mul_right_cancel₀ (phase_ne y x)
  rw [phase_comm_mul, ← sq, phase_period_sq hy hx]

lemma multiplier_ne (d : ℤ) (u l x : P) : multiplier d u l x ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (delta_ne _)) (phase_ne _ _)

lemma multiplier_mul (d e : ℤ) (u v l x : P) :
    multiplier (d+e) (u+v) l x = multiplier d u l x * multiplier e v l x := by
  unfold multiplier
  rw [Int.cast_add, add_mul, add_add_add_comm (_ * x), phase_add_right, zpow_add₀ (delta_ne _)]
  ring

lemma multiplier_add (d : ℤ) (u x : P) {l k : P} (hl : Period l) (hk : Period k) :
    multiplier d u (l+k) x = multiplier d u l (x+k) * multiplier d u k x := by
  unfold multiplier
  rw [delta_add hl hk, mul_zpow, mul_zpow, phase_add_left, mul_add, add_right_comm (_ * x),
    phase_add_right l _ (_ * k), ← zsmul_eq_mul k d, phase_zsmul_right]
  ring

end OAI.NumberTheory.Langlands.ED.Code
