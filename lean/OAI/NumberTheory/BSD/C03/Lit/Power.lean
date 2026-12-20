module

public import OAI.NumberTheory.BSD.C03.Lit.Defs

/-!
# A common convention for exponents at literal scale

`powerNat x D` is the nonnegative floor of `x * K D`. For nonnegative rational
`x`, this is exactly `x * K D` for sufficiently divisible `D`. We supply lemmas for
this fact and for the application to literal powers.

This file is shared infrastructure (including for C15/PK). See also the
definition of `dlarge` and `K` in `OAI.NumberTheory.BSD.C03.Lit.Defs`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Lit

/-- Literal exponent for depth `x`; the floor is exact for nonnegative rational
`x` and sufficiently divisible `D`. -/
def powerNat (x : ℝ) (D : ℕ+) : ℕ := ⌊x * K D⌋₊

variable {x y : ℝ} {u v : ℚ}

lemma powerNat_mono (h : x ≤ y) (D : ℕ+) : powerNat x D ≤ powerNat y D :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

@[simp] lemma powerNat_zero (D : ℕ+) : powerNat 0 D = 0 := by simp [powerNat]
@[simp] lemma powerNat_one (D : ℕ+) : powerNat 1 D = K D := by simp [powerNat]

lemma powerNat_eq_zero (hx : x ≤ 0) (D : ℕ+) : powerNat x D = 0 :=
  Nat.eq_zero_of_le_zero ((powerNat_mono hx D).trans_eq (powerNat_zero D))

lemma powerNat_le (hx : 0 ≤ x) (D : ℕ+) : (powerNat x D : ℝ) ≤ x * K D :=
  Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg _))

lemma lt_powerNat_add_one (x : ℝ) (D : ℕ+) : x * K D < powerNat x D + (1 : ℝ) :=
  Nat.lt_floor_add_one _

lemma tendsto_powerNat (hx : 0 < x) : Tendsto (powerNat x) dlarge atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp K_tendsto).const_mul_atTop hx)

lemma eventually_powerNat_pos (hx : 0 < x) : ∀ᶠ D in dlarge, 0 < powerNat x D :=
  (tendsto_powerNat hx).eventually (eventually_gt_atTop _)

lemma tendsto_powerNat_div (hx : 0 ≤ x) :
    Tendsto (fun D => (powerNat x D : ℝ) / K D) dlarge (𝓝 x) := by
  have hK : Tendsto (fun D => (K D : ℝ)) dlarge atTop := tendsto_natCast_atTop_atTop.comp K_tendsto
  have hlo : Tendsto (fun D => x - 1 / (K D : ℝ)) dlarge (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hK)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro D
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr (K_pos D))]
    exact (lt_powerNat_add_one ..).le
  · intro D
    rw [div_le_iff₀ (Nat.cast_pos.mpr (K_pos D))]
    exact powerNat_le hx _

lemma eventually_powerNat_lt (hx : 0 ≤ x) (h : x < y) :
    ∀ᶠ D in dlarge, powerNat x D < powerNat y D := by
  filter_upwards [tendsto_powerNat_div hx |>.eventually_lt
    (tendsto_powerNat_div (hx.trans h.le)) h] with D hD
  exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (K_pos D))).mp hD

lemma powerNat_natCast (m : ℕ) (D : ℕ+) : powerNat m D = m * K D := by
  rw [powerNat, ← Nat.cast_mul, Nat.floor_natCast]

lemma powerNat_cast (hu : 0 ≤ u) {D : ℕ+} (hD : u.den ∣ K D) :
    (powerNat u D : ℚ) = u * K D := by
  obtain ⟨d, hd⟩ := hD
  let m := u.num.toNat * d
  have hm : u * K D = (m : ℚ) := by
    rw [hd, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, ← Int.toNat_of_nonneg
      (Rat.num_nonneg.mpr hu)]
    rw [Int.cast_natCast]; exact (Nat.cast_mul ..).symm
  have hm' : (u : ℝ) * K D = (m : ℝ) := by exact_mod_cast hm
  rw [powerNat, hm', Nat.floor_natCast, hm]

lemma eventually_powerNat_cast (hu : 0 ≤ u) :
    ∀ᶠ D in dlarge, (powerNat u D : ℚ) = u * K D := by
  filter_upwards [dlarge_dvd u.den_pos] with D hD
  exact powerNat_cast hu (hD.trans (dvd_pow_self _ (by decide)))

lemma eventually_powerNat_cast_real (hu : 0 ≤ u) :
    ∀ᶠ D in dlarge, (powerNat u D : ℝ) = (u : ℝ) * K D := by
  filter_upwards [eventually_powerNat_cast hu] with D hD
  exact_mod_cast hD

lemma eventually_powerNat_add (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᶠ D in dlarge, powerNat ↑(u + v) D = powerNat u D + powerNat v D := by
  filter_upwards [eventually_powerNat_cast hu, eventually_powerNat_cast hv,
    eventually_powerNat_cast (add_nonneg hu hv)] with D hud hvd hd
  apply_fun (Nat.cast : ℕ → ℚ)
  · rw [hd, add_mul, Nat.cast_add, hud, hvd]
  · exact Nat.cast_injective

lemma eventually_powerNat_natCast_mul (hu : 0 ≤ u) (m : ℕ) :
    ∀ᶠ D in dlarge, powerNat ↑((m : ℚ) * u) D = m * powerNat u D := by
  filter_upwards [eventually_powerNat_cast hu,
    eventually_powerNat_cast (mul_nonneg (Nat.cast_nonneg m) hu)] with D hud hd
  apply_fun (Nat.cast : ℕ → ℚ)
  · rw [hd, mul_assoc, Nat.cast_mul, hud]
  · exact Nat.cast_injective

lemma eventually_powerNat_dvd (hu : 0 ≤ u) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ D in dlarge, m ∣ powerNat u D := by
  filter_upwards [eventually_powerNat_natCast_mul (div_nonneg hu (Nat.cast_nonneg m)) m] with D hd
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hd
  rw [hd]; exact dvd_mul_right _ _

variable {A : Type*}

/-- Literal power of a fixed element (e.g., section of a positive-semidefinite
polarization). -/
def power [Monoid A] (s : A) (x : ℝ) (D : ℕ+) : A := s ^ powerNat x D

section monoid
variable [Monoid A]

@[simp] lemma one_power (x : ℝ) : power (1 : A) x = 1 :=
  funext fun _ => one_pow _

@[simp] lemma power_zero (s : A) : power s 0 = 1 := by
  ext; simp [power]

lemma power_add (hu : 0 ≤ u) (hv : 0 ≤ v) (s : A) :
    power s ↑(u + v) =ᶠ[dlarge] power s u * power s v := by
  filter_upwards [eventually_powerNat_add hu hv] with D hd
  rw [power, hd, pow_add]; rfl

lemma power_natCast_mul (hu : 0 ≤ u) (s : A) (n : ℕ) :
    power s ↑((n : ℚ) * u) =ᶠ[dlarge] power (s^n) u := by
  filter_upwards [eventually_powerNat_natCast_mul hu n] with D hd
  rw [power, hd, pow_mul]; rfl

end monoid

lemma mul_power [CommMonoid A] (s t : A) (x : ℝ) : power (s*t) x = power s x * power t x :=
  funext fun _ => mul_pow ..

lemma zero_power [MonoidWithZero A] (hx : 0 < x) :
    power (0 : A) x =ᶠ[dlarge] 0 := by
  filter_upwards [eventually_powerNat_pos hx] with D hd
  exact zero_pow hd.ne'

end OAI.NumberTheory.BSD.Lit
