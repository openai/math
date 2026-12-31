module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadBark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Totals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerBasin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Hard localization

Small helper shared by physical recovery and Ward estimates on junction wings.
In a hard sector of bounded degree we can pin the radius cost exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

section
variable [BookTheory]
variable {s : Stage} {b : Book} {m : Ink b.Wave} {δ d : K}

theorem Book.Valid.exact_energy (hb : b.Valid s) (hs : s.Valid) (hm : m.card ≤ s.shelves)
    (sect : b.Sector s m) (hard : (b.charge m.word).2 ≠ 0) (seed : s.seed δ)
    (energy : s.Energy (b.tine s m δ) d) :
    ExactPrice (-s.belt) d := by
  let l := b.tine s m δ
  have mc : m.card ≤ s.storeCap :=
    hm.trans (by exact_mod_cast show (s.shelves : ℝ) ≤ s.storeCap from by xpay [])
  obtain ⟨aud,near⟩ := (hb.laws hs).shift mc sect hard
    (seed.mono (by xpay s.weight_pos []))
  have pitch : ExactPrice (-s.belt) l.pitch := by
    rw [← sub_add_cancel l.pitch (b.hub s m), add_comm]
    exact ((hb.laws hs).exact_hub mc sect hard).add (near.high (by xpay s.weight_pos []))
  rw [← sub_add_cancel d l.pitch, add_comm]
  apply pitch.add
  by_contra lo
  have bad := aud.low.mul (Low.pow lo 2)
  rw [Nat.cast_ofNat] at bad
  exact bad (Price.high energy (by xpay s.weight_pos []))

end

namespace Pay
open Recovery

lemma ξ_exact [PlaneTheory] {s : Stage} (hs : s.Valid) (x : K) :
    ExactPrice 0 (s.ξ x) := (hs.frame.plane.bounds.ξ_unit x).exactPrice

section

variable [PlaneTheory] {s : Stage} (hs : s.Valid) {u : K4} {e : ℤˣ}
include hs

lemma far (h : mon (-s.bandN) ≤ ((e : ℤ) : K) * u 2) :
    2 < ((e : ℤ) : K) * Soft.lane s u := by
  rw [Soft.lane, ← mul_div_assoc, lt_div_iff₀ (show 0 < s.ξ (u 3) from hs.frame.plane.ξ_pos _)]
  exact lt_of_lt_of_le (Basin.smaller ((Price.ofNat 2).mul (ξ_exact hs _).price)
    (ExactPrice.mon _).low (mon_pos _) (by xpay s.weight_pos [])) h

lemma wing_far (h : wing s e (u 2) ≠ 0) : 2 < ((e : ℤ) : K) * Soft.lane s u :=
  far hs (wing_bounds h).1.le

lemma lane_exact {r} :
    ExactPrice r (Soft.lane s u) ↔ ExactPrice r (u 2) := by
  have ξ := ξ_exact hs (u 3)
  have ne : s.ξ (u 3) ≠ 0 := (hs.frame.plane.ξ_pos _).ne'
  rw [Soft.lane]
  exact ⟨fun h => by simpa only [add_zero, div_mul_cancel₀ _ ne] using h.mul ξ,
    fun h => by simpa only [sub_zero] using h.div ξ⟩

lemma dichotomy (h : ExactPrice (-s.belt) (Soft.lane s u)) :
    let x := ((e : ℤ) : K) * u 2
    x < 0 ∨ (2 * mon (-s.bandN) < x ∧ x < mon (-s.pitchR)) := by
  intro x
  have hx := (lane_exact hs).mp h
  have ex : ExactPrice (-s.belt) x := by
    rcases Int.units_eq_one_or e with rfl|rfl
    · simpa [x]
    · simpa [x] using hx.neg
  rcases ex.ne_zero.lt_or_gt with neg | pos
  · exact .inl neg
  refine .inr ⟨?_, ?_⟩
  · exact Basin.smaller ((Price.ofNat 2).mul (Price.mon _)) ex.low pos (by xpay s.weight_pos [])
  · exact Basin.smaller ex.price (ExactPrice.mon _).low (mon_pos _) (by xpay s.weight_pos [])

lemma wing_exact (h : ExactPrice (-s.belt) (Soft.lane s u)) :
    wing s e (u 2) = if 0 < ((e : ℤ) : K) * Soft.lane s u then 1 else 0 := by
  have p : 0 < s.ξ (u 3) := hs.frame.plane.ξ_pos _
  simp only [Soft.lane, ← mul_div_assoc, div_pos_iff_of_pos_right p]
  rcases dichotomy hs (e := e) h with neg | ⟨lo, hi⟩
  · rw [ite_eq_right neg.asymm, wing_zero neg.le]
  · rw [ite_eq_left ((mul_pos zero_lt_two (mon_pos _)).trans lo), wing_one lo.le hi.le]

end
end Pay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
