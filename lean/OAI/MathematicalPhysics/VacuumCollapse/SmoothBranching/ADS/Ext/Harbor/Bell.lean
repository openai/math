module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Seat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.ScopedNS

/-!
# The compact slow frequency

Preparation for clocks (ADS rattach). Choose a rational frequency at the
compact end for each raw world, rounding the slow frequency predicted
there. Use a common denominator at that world, also in setting further
lattices. It needn't be dyadic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

noncomputable section
section
open scoped RealArith
open Ultra ZoomCalc Wave

variable [Request] [Design] [Block]

section
variable [UIdx]

lemma m_small : m ≤ 1/32 := by
  have n : 5 ≤ S 800 := le_trans (le_trans (show (5:ℕ) ≤ 2^3 by decide)
    (Nat.pow_le_pow_right (by decide) (by decide)))
    (le_trans (Slot.base_step _).le (S_start (by decide)))
  have t : 1 ≤ -Real.log d := by
    simpa only [pow_zero] using Scene.tiny.log (Nat.zero_le _)
  have s : d ≤ 1/2 := by
    have a := Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)
    rw [Real.log_inv] at a
    rw [one_div, le_inv_comm₀ d_pos zero_lt_two]
    rarith [a,t]
  rw [m, Real.rpow_natCast]
  exact (pow_le_pow_of_le_one d_pos.le d_lt_one.le n).trans
    ((pow_le_pow_left₀ d_pos.le s _).trans (by rarith []))

def denom : ℝ := ⌈(m^2)⁻¹⌉

lemma denom_lo : 1 ≤ denom * m^2 :=
  (inv_le_iff_one_le_mul₀ (pow_pos m_pos _)).mp (Int.le_ceil _)

lemma denom_bounds : 1 ≤ denom ∧ denom ≤ (m ^ 4)⁻¹ := by
  have half : m ^ 2 ≤ 1/2 := by
    rarith [pow_le_pow_left₀ m_pos.le m_small 2]
  have hp := pow_pos m_pos 2
  constructor
  · exact le_trans (by rw [le_inv_comm₀ zero_lt_one hp, inv_one]; rarith [half])
      (Int.le_ceil ((m^2)⁻¹))
  · have big : 2 ≤ (m^2)⁻¹ := (le_inv_comm₀ zero_lt_two hp).mpr (one_div (2:ℝ) ▸ half)
    refine (Int.ceil_lt_add_one _).le.trans ?_
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, ← inv_pow (m^2)]
    rarith [big, sq_nonneg ((m^2)⁻¹-1)]

lemma denom_pos : 0 < denom := zero_lt_one.trans_le denom_bounds.1

variable [Seat]

def aim : ℝ := min (4*m) (max m (m * rep (2*K.pi / Seat.t)))

def freq : ℝ := ⌈aim * denom⌉ / denom

lemma aim_bounds : m ≤ aim ∧ aim ≤ 4*m :=
  ⟨le_min (by rarith [m_pos]) (le_max_left _ _), min_le_left _ _⟩

lemma freq_aim : aim ≤ freq ∧ freq ≤ aim + m^2 :=
  ⟨(le_div_iff₀ denom_pos).mpr (Int.le_ceil _),
   (div_le_iff₀ denom_pos).mpr ((Int.ceil_lt_add_one _).le.trans (by rarith [denom_lo]))⟩

lemma freq_five : m ≤ freq ∧ freq ≤ 5*m :=
  ⟨aim_bounds.1.trans freq_aim.1,
   freq_aim.2.trans (by rarith [aim_bounds.2, m_pos, mul_le_mul_of_nonneg_left m_small m_pos.le])⟩

lemma bounds : m^2 ≤ freq ∧ freq ≤ m^(0.5 : ℝ) := by
  have s := mul_le_mul_of_nonneg_left m_small m_pos.le
  refine ⟨le_trans (by rarith [s, m_pos]) freq_five.1, freq_five.2.trans ?_⟩
  rw [show (0.5 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by rarith [s,m_pos])

end

@[instance_reducible] public def makeBell [Seat] : Bell where
  slow := freq
  den := denom
  slow_bounds := bounds
  den_bounds := denom_bounds
  int := ⟨_,rfl⟩
  int_mul := ⟨_, div_mul_cancel₀ _ denom_pos.ne'⟩

variable [Seat]

public class Tuned [Bell] : Prop where
  bounds [UIdx] : m ≤ Bell.slow ∧ Bell.slow ≤ 5 * m
  tune : |K.of Bell.slow - mon (s 800) * (2 * K.pi / Seat.t)| ≤ mon (s 800) ^ 2

lemma seat_ratio :
    1 ≤ 2 * K.pi / Seat.t ∧ 2 * K.pi / Seat.t ≤ 4 := by
  have hp : 0 < Real.pi / 2 := (half_pos Real.pi_pos)
  have h : |Seat.t - K.pi| < K.pi / 2 := by
    have h := (Seat.t_price.high zero_lt_one).abs_lt (ExactPrice.real hp.ne').low
    rw [map_div₀, map_ofNat, ← K.pi, abs_of_pos (half_pos K.pi_pos)] at h
    exact h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  refine ⟨(le_div_iff₀ Seat.t_pos).mpr ?_, (div_le_iff₀ Seat.t_pos).mpr ?_⟩
  · rw [one_mul, two_mul]
    exact sub_le_iff_le_add.mp (h₂.le.trans (half_le_self K.pi_pos.le))
  · have q := le_sub_iff_add_le.mp h₁.le
    rw [neg_add_eq_sub, sub_half] at q
    rw [show (4:K) = 2*2 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀' zero_lt_two).mp q) zero_lt_two.le

lemma read_aim (m' : K) (hm : 0 < m') (r : Reads m' m) :
    Reads (m' * (2 * K.pi / Seat.t)) aim := by
  let z := 2 * K.pi / Seat.t
  have l : m' ≤ m' * z := le_mul_of_one_le_right hm.le seat_ratio.1
  have u : m' * z ≤ 4 * m' := (mul_le_mul_of_nonneg_left seat_ratio.2 hm.le).trans_eq (mul_comm _ _)
  have h := ((Reads.ofNat 4).mul r).min (r.max (r.mul (.rep z)))
  rw [max_eq_right l, min_eq_right u] at h
  exact h

attribute [local instance] makeBell

public theorem tuned : @Tuned _ _ _ _ makeBell where
  bounds := freq_five
  tune := by
    have r : Reads (mon (s 800)) m :=
      (Reads.mon _).congr (.of_forall (stepR_eq _))
    have mf : Moderate freq :=
      (((Reads.ofNat 5).mul r).moderate.of_bound
        (.of_le (.of_forall (m_pos.le.trans freq_five.1)) (.of_forall freq_five.2)))
    refine (mf.reads.sub (read_aim _ (mon_pos _) r)).abs.le (r.pow 2) (.of_forall ?_)
    intro i
    rw [abs_of_nonneg (sub_nonneg.mpr freq_aim.1)]
    rarith [freq_aim.2]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.makeBell
  SmoothBranching.ADS.Ext.Harbor.tuned

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
