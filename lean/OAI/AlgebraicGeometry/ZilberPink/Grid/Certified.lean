module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Rounding
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Main
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid

open Nonstandard Nonstandard.RealAPI Nonstandard.ComplexAPI
variable [M : World] [Arith M]

/-- Rounded power exponent (can be unlimited). -/
def stamp (k x : ★ ℝ) := zoom (sLog k) (sLog x)

variable {k x y : ★ ℝ}

@[simp] theorem trim_stamp (k x : ★ ℝ) : trim (stamp k x) = stamp k x :=
  trim_zoom ..

theorem stamp_mul (hx : x ≠ 0) (hy : y ≠ 0) : stamp k (x*y) = stamp k x + stamp k y := by
  simp [stamp,log_mul hx hy]

@[simp] theorem stamp_one (k : ★ ℝ) : stamp k 1 = 0 := by simp [stamp]

@[simp] theorem stamp_inv (k x : ★ ℝ) : stamp k x⁻¹ = -stamp k x := by
  simp [stamp,log_inv]

theorem stamp_div (hx : x ≠ 0) (hy : y ≠ 0) : stamp k (x/y) = stamp k x - stamp k y := by
  simp [div_eq_mul_inv,stamp_mul hx (inv_ne_zero hy),sub_eq_add_neg]

theorem stamp_pow (hx : x ≠ 0) (n : ℕ) : stamp k (x^n) = n * stamp k x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,stamp_mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

theorem stamp_self (hk : Huge k) : stamp k k = 1 := zoom_self hk.log.pos.ne'

theorem stamp_mono (hk : Huge k) (hx : 0 < x) (h : x ≤ y) : stamp k x ≤ stamp k y :=
  zoom_mono hk.log.pos.le (log_le_log hx h)

theorem stamp_rpow (hk : Huge k) (x : ★ ℝ) : stamp k (k ^ x) = trim x := by
  rw [stamp,zoom_apply,log_rpow hk.pos,mul_div_cancel_right₀ _ hk.log.pos.ne']

theorem stamp_cost (hk : Huge k) (hx : 0 < x) {r : ℝ} :
    stamp k x ≤ realEmbed r ↔ Cost k r x := by
  rw [cost_iff_exponent hk]
  constructor
  · intro h
    let a := max (sLog x / sLog k) (realEmbed r)
    have e : trim a = realEmbed r := by
      rw [stamp,zoom_apply] at h
      rw [show a = _ from rfl, trim_max,trim_real,max_eq_right h]
    have l : Limited a := limited_trim.mp (e.symm ▸ Limited.map_real ..)
    refine ⟨a,l,?_,?_⟩
    · rw [trim_of_limited l] at e
      exact realEmbed.injective e
    · rw [← exp_log hx, ← exp_log (rpow_pos_of_pos hk.pos a),exp_le_exp,log_rpow hk.pos]
      exact (div_le_iff₀ hk.log.pos).mp (le_max_left ..)
  · rintro ⟨z,l,rfl,h⟩
    rw [← trim_of_limited l, ← stamp_rpow hk]
    exact stamp_mono hk hx h

theorem stamp_subpower (hk : Huge k) (hx : 0 < x) : stamp k x ≤ 0 ↔ Subpower k x := by
  rw [← map_zero realEmbed,stamp_cost hk hx]; rfl

-- Small cnorm helpers.

theorem cnorm_pos {z : ★ ℂ} (h : z ≠ 0) : 0 < cnorm z :=
  lt_of_le_of_ne (cnorm_nonneg _) (Ne.symm (mt cnorm_eq_zero.mp h))

theorem cnorm_pow (z : ★ ℂ) (n : ℕ) : cnorm (z^n) = cnorm z ^ n := by
  induction n <;> simp_all [pow_succ]

theorem cnorm_div (z w : ★ ℂ) : cnorm (z/w) = cnorm z / cnorm w := by
  simp [div_eq_mul_inv]

theorem cnorm_of_nonneg (hx : 0 ≤ x) : cnorm (x : ★ ℂ) = x := by
  rw [cnorm_real,max_eq_left (by linarith)]

end OAI.AlgebraicGeometry.ZilberPink.Grid
