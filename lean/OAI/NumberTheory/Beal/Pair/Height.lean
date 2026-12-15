module
public import OAI.NumberTheory.Beal.Cyclic.RationalBounds
public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.DegreeTwelve
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair
open Cyclic Real

private theorem bits {x : ℕ} (hx : 0 < x) (n : ℕ) :
    x < 2^n ↔ log x < n * log 2 := by
  rw [← log_pow, log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

private theorem gap_add {x y H : ℝ} (px : 0 < x) (py : 0 < y) (n : ℕ)
    (hx : log x ≤ H) (hy : log y ≤ H - n * log 2) :
    log (x+y) ≤ H + 1 / 2^n := by
  rw [log_le_iff_le_exp px] at hx
  rw [log_le_iff_le_exp py, exp_sub, ← log_pow, exp_log (by positivity)] at hy
  rw [log_le_iff_le_exp (by positivity), exp_add]
  calc x + y ≤ exp H + exp H / 2^n := add_le_add hx hy
    _ = exp H * (1/2^n + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le

variable {X Y Z : ℕ}

private theorem half (h : PrimitiveSum X Y Z) (ord : Z ≤ Y) :
    logHt X Y Z ≤ log 2 + log Y := by
  have px := h.a_pos
  have py := h.b_pos
  have x := h.a_le
  have hm : 0 < max X (max Y Z) := by omega
  have le : max X (max Y Z) ≤ 2*Y := by omega
  rw [← log_mul (by norm_num) (by positivity)]
  exact log_le_log (by exact_mod_cast hm) (by exact_mod_cast le)

private theorem close (h : PrimitiveSum X Y Z)
    (gap : log Z ≤ logHt X Y Z - 15 * log 2) :
    logHt X Y Z - 0.001 ≤ log X ∧ logHt X Y Z - 0.001 ≤ log Y := by
  have aux (T : ℕ) (pt : 0 < T) (ht : max X (max Y Z) ≤ T+Z) :
      logHt X Y Z - 0.001 ≤ log T := by
    have pz := h.c_pos
    by_contra! small
    have u : logHt X Y Z ≤ log ((T : ℝ) + Z) := by
      have hm : 0 < max X (max Y Z) := by omega
      exact log_le_log (by exact_mod_cast hm) (by exact_mod_cast ht)
    replace u := u.trans (gap_add (by positivity) (by positivity) 14 small.le
      (by push_cast; linarith only [gap, log_two_gt_d9]))
    linarith only [u]
  exact ⟨aux X h.a_pos (by have := h.b_le; omega), aux Y h.b_pos (by have := h.a_le; omega)⟩

private theorem root_bound (h : PrimitiveSum X Y Z) (n : ℕ)
    (gap : log Z ≤ logHt X Y Z - 3 * n * log 2) :
    log ((Y : ℝ)^((1 : ℝ)/3) + (Z : ℝ)^((1 : ℝ)/3)) ≤
      logHt X Y Z / 3 + 1 / 2^n := by
  have py := h.b_pos
  have pz := h.c_pos
  apply gap_add (by positivity) (by positivity)
  · rw [log_rpow (by positivity)]
    linarith only [h.logb_le]
  · rw [log_rpow (by positivity)]
    linarith only [gap]

private theorem combo (d6 : DegreeSix) {j k : ℕ} {a b : ℝ}
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full j Y) (fz : Full k Z)
    (aok : ShortWeight j a) (bok : LongWeight k b)
    (big : 30 ≤ logHt X Y Z) :
    a * log Y + b * log Z ≤ logHt X Y Z / 3 + 2.333 := by
  have est := d6.bound h.bca aok bok fy fz fx
  rwa [show logHt Y Z X = logHt X Y Z by unfold logHt; rw [← max_assoc, max_comm _ X],
    max_eq_left (by linarith only [big])] at est

public theorem bound357 (rb : RationalBounds) (d6 : DegreeSix)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 5 Y) (fz : Full 7 Z)
    (ord : Z ≤ Y) :
    Y < 2^129 ∧ Z < 2^99 := by
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  rcases lt_or_ge (logHt X Y Z) (99 * log 2) with sm | big
  · exact ⟨by linarith only [sm, ln, h.logb_le], h.logc_le.trans_lt sm⟩
  have d := combo d6 h fx fy fz .five .seven (by linarith only [big, ln])
  obtain ⟨cx, cy⟩ := close h (by linarith only [big, d, half h ord, ln])
  have lim : logHt X Y Z < 129 * log 2 := by
    by_contra! ge
    have arch := root_bound h 10 (by push_cast; linarith only [ge, d, cy, ln])
    linarith only [rb.c6 h fx fy (fz.mono (by decide)), ge, ln, arch, cx, h.logb_le]
  exact ⟨h.logb_le.trans_lt lim, by linarith only [lim, cy, d, ln]⟩

public theorem bound375 (rb : RationalBounds) (d6 : DegreeSix)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 7 Y) (fz : Full 5 Z)
    (ord : Z ≤ Y) :
    Y < 2^99 ∨ (Y < 2^102 ∧ Z < 2^75) := by
  rcases lt_or_ge (logHt X Y Z) (99 * log 2) with sm | big
  · left; rw [bits h.b_pos]; push_cast; exact h.logb_le.trans_lt sm
  right
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  have d := combo d6 h fx fy fz .seven .five (by linarith only [big, ln])
  have gap : log Z ≤ logHt X Y Z - 21 * log 2 := by
    linarith only [big, d, half h ord, ln]
  obtain ⟨cx, cy⟩ := close h (by linarith only [gap, ln])
  have lim : logHt X Y Z < 102 * log 2 := by
    have arch := root_bound h 7 (by push_cast; linarith only [gap])
    rw [add_comm (_ ^ _)] at arch
    linarith only [rb.c6 h.acb fx fz (fy.mono (by decide)), ln, arch, cx, cy, d]
  exact ⟨h.logb_le.trans_lt lim, by linarith only [lim, cy, d, ln]⟩

public theorem bound355 (d6 : DegreeSix) (d12 : DegreeTwelve)
    (h : PrimitiveSum X Y Z) (fx : Full 3 X) (fy : Full 5 Y) (fz : Full 5 Z)
    (ord : Z ≤ Y) :
    Y < 2^191 ∧ Z < 2^165 := by
  rw [bits h.b_pos, bits h.c_pos]
  push_cast
  have ln := log_two_gt_d9
  rcases lt_or_ge (logHt X Y Z) (165 * log 2) with sm | big
  · exact ⟨by linarith only [sm, ln, h.logb_le], h.logc_le.trans_lt sm⟩
  have d := combo d6 h fx fy fz .five .five (by linarith only [big, ln])
  have gap : (2:ℝ)^8 * Z ≤ Y := by
    have py := h.b_pos
    have pz := h.c_pos
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    push_cast
    linarith only [big, d, half h ord, ln]
  have lim := d12.sharp h.acb fx (fz.mono (by decide)) (fy.mono (by decide))
    (by exact_mod_cast gap)
  rw [max_comm Z Y] at lim
  have lim' : logHt X Y Z < 191 * log 2 := by
    have hm : 0 < max X (max Y Z) := by have := h.a_pos; omega
    rw [bits hm] at lim
    push_cast only [Nat.cast_ofNat] at lim
    exact lim
  exact ⟨h.logb_le.trans_lt lim', by linarith only [lim', half h ord, d, ln]⟩

end OAI.NumberTheory.Beal.Pair
