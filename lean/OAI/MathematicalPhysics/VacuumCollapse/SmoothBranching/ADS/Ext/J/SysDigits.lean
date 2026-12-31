module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBeatLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Probe digit ranges

Parameter arithmetic for the ADS junction system, including the width
increase along digit layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast]

namespace Params
variable (p : Params) {i j : ℕ}

theorem tCost_pos : 0 < p.tCost := by eprice [p.weight_pos]

theorem digit_pos (j : ℕ) : 0 < p.digit j := by
  exact add_pos_of_pos_of_nonneg (by eprice [p.weight_pos])
    (mul_nonneg (Nat.cast_nonneg _) (by eprice [p.weight_pos]))

theorem digit_zero : p.digit 0 = p.downbeat := by
  rw [digit, Nat.cast_zero, zero_mul, add_zero]

theorem digit_succ (j : ℕ) : p.digit (j+1) = p.digit j + p.bandN := by
  rw [digit, digit, Nat.cast_add_one, add_mul, one_mul, add_assoc]

theorem digit_strictMono : StrictMono p.digit :=
  strictMono_nat_of_lt_succ fun j => by
    rw [p.digit_succ]
    exact lt_add_of_pos_right _ (by eprice [p.weight_pos])

theorem downbeat_le_digit (j : ℕ) : p.downbeat ≤ p.digit j :=
  p.digit_zero ▸ p.digit_strictMono.monotone (Nat.zero_le j)

theorem le_finale_iff : j ≤ p.finale ↔ p.digit j ≤ 500*p.goal := by
  have h : 0 < p.bandN := by eprice [p.weight_pos]
  have g : 0 ≤ 500*p.goal - p.downbeat := by eprice [p.weight_pos]
  rw [finale, Nat.le_floor_iff (div_nonneg g h.le), le_div_iff₀ h, le_sub_iff_add_le']

theorem finale_le : p.finale ≤ p.m.v 241 := by
  suffices p.finale < p.m.v 241 from this.le
  rw [← not_le, p.le_finale_iff, not_le]
  eprice [p.weight_pos]

theorem probeLen_pos (j : ℕ) : 0 < p.probeLen j :=
  Nat.ceil_pos.mpr (div_pos (p.digit_pos j) p.tCost_pos)

theorem digit_le_probeLen (j : ℕ) : p.digit j ≤ p.probeLen j * p.tCost :=
  (div_le_iff₀ p.tCost_pos).mp (Nat.le_ceil _)

theorem probeLen_lo (j : ℕ) : p.m.v 231.49 < p.probeLen j := by
  rw [probeLen, Nat.lt_ceil, lt_div_iff₀ p.tCost_pos]
  exact lt_of_lt_of_le (by eprice [p.weight_pos]) (p.downbeat_le_digit j)

theorem probeLen_hi (hj : j ≤ p.finale) : p.probeLen j ≤ p.m.v 241 := by
  rw [probeLen, Nat.ceil_le, div_le_iff₀ p.tCost_pos]
  exact (p.le_finale_iff.mp hj).trans (by eprice [p.weight_pos])

theorem probeLen_tight (j : ℕ) :
    p.probeLen j * p.tCost < p.digit j + p.tCost := by
  rw [← lt_div_iff₀ p.tCost_pos, add_div, div_self p.tCost_pos.ne']

  exact Nat.ceil_lt_add_one (div_pos (p.digit_pos _) p.tCost_pos).le

theorem width_zero : p.width 0 = 1.2 * p.fy p.b' := by
  rw [width, Nat.cast_zero, mul_zero, zero_div, add_zero]

theorem width_strictMono : StrictMono p.width := by
  have h : 0 < p.fy p.b' := by eprice [p.weight_pos]
  intro i j hij
  exact mul_lt_mul_of_pos_right (add_lt_add_right (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by norm_num)) (by positivity)) _) h

theorem width_le (hj : j ≤ p.finale + 2) : p.width j ≤ 1.6 * p.fy p.b' := by
  refine (p.width_strictMono.monotone hj).trans ?_
  rw [width, Nat.cast_add, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  norm_num

end Params

namespace Stage
open scoped DPrice

variable [Zoom] (s : Stage)

theorem probeLen_leaf (j : ℕ) : s.probeLen j * s.leaf j = s.digit j := by
  rw [leaf, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (s.probeLen_pos _).ne')]

theorem leaf_le (j : ℕ) : s.leaf j ≤ s.tCost := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (s.probeLen_pos j))).mpr
  rw [mul_comm]
  exact s.digit_le_probeLen j

theorem leaf_lo (j : ℕ) :
    s.tCost - s.fy (1 / s.v 231.48) < s.leaf j := by
  apply (lt_div_iff₀ (Nat.cast_pos.mpr (s.probeLen_pos j))).mpr
  have h : s.tCost ≤ s.probeLen j * s.fy (1 / s.v 231.48) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s.probeLen_lo j).le)
      (by eprice [s.weight_pos])).trans' (by eprice [s.weight_pos])
  rw [mul_comm, mul_sub, sub_lt_iff_lt_add]
  exact (s.probeLen_tight j).trans_le (add_le_add_right h _)

variable {s} {j : ℕ} {i : Beat}

theorem Valid.scale_pos (hs : s.Valid) : 0 < s.scale :=
  K.sqrt_pos.mpr (mul_pos (mon_pos _) hs.frame.drift.τ_pos)

theorem Valid.scale_price (hs : s.Valid) :
    Price ((-s.bandN - s.fy s.geom)/2) s.scale := by
  apply Price.sqrt (a := s.n * s.frame.τ)
  rw [Params.n]
  dprice s.weight_pos [hs.frame.drift.τ_price]

theorem Valid.scale_low (hs : s.Valid) :
    Low ((-s.bandN + s.fy s.geom)/2) s.scale := by
  apply Low.sqrt (a := s.n * s.frame.τ) _ (K.sqrt_pos.mp hs.scale_pos).le
  rw [Params.n]
  dprice s.weight_pos [hs.frame.drift.τ_inv_price, hs.frame.drift.τ_pos.ne']

theorem Allows.need (h : s.Allows (s.width j) i) (hj : j ≤ s.finale) (hi : i.Up) :
    s.Need j i := by
  refine ⟨hj, hi, h.1, Beat.mem_box_of_price h.2 (neg_lt_neg ?_)⟩
  exact left_lt_add_div_two.mpr (s.width_strictMono (Nat.lt_succ_self _))

theorem Need.allows (h : s.Need j i) : s.Allows (s.width (j+1)) i :=
  ⟨h.2.2.1, (Beat.price_of_mem_box h.2.2.2).mono (neg_le_neg
    (add_div_two_lt_right.mpr (s.width_strictMono (Nat.lt_succ_self _))).le)⟩

theorem Need.broad (h : s.Need j i) : s.Allows (1.6 * s.fy s.b') i :=
  h.allows.mono (s.width_le (Nat.add_le_add h.1 (by decide)))

theorem lifts_need (s : Stage) {A R : Type} [Reps A R] {j : A → ℕ} {i : A → Beat}
    {U : Set A} (hj : LiftsOn j U) (hi : LiftsOn i U) :
    LiftsOn (fun a => s.Need (j a) (i a)) U :=
  .and (hj.standard (· ≤ s.finale))
    (.and (Beat.lifts_up hi)
      (.and (.imp (.const _) (hi.snd.eq (.const _))) (Beat.lifts_box hi (hj.standard _))))

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
