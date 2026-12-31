module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Small divisors from glider arithmetic

The gap hypothesis concerns a nonzero combination of fast and spin
indices at a rational surrogate rotation. The lemmas here treat the
homological divisors with the *actual* rotation, including also pure
rotation divisors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid

set_option autoImplicit false

@[expose] public section

open scoped DPrice

open ZoomCalc

variable [Zoom]

private theorem integer_low {z : K} (hz : IntK z) (hne : z ≠ 0) : Low 0 z := by
  refine ExactPrice.one.low.of_abs_le ?_
  rw [abs_one]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [abs_of_neg h]
    simpa using IntK.zero.add_one_le hz.neg (neg_pos.mpr h)
  · rw [abs_of_pos h]
    simpa using IntK.zero.add_one_le hz h

variable [Request] [Design] [Forecast] {s : Stage}

/-- When the divisor is not forced to vanish at the rational, a weak loss suffices. -/
theorem smallDivisor'
    (hs : s.Valid) {a b j m : K}
    (ha : IntK a) (hb : IntK b) (hj : IntK j) (hm : IntK m)
    (pa : Price (s.fy (-(100 * s.b'))) a)
    (pb : Price (s.fy (-(100 * s.b'))) b)
    (pj : Price (-(s.ny (s.v 230.449))) j)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ j * s.P + m * s.Q ≠ 0) :
    Low (s.fy (4 * s.ν)) (s.τ * (a * s.fast) + b * s.Ω + j * s.Φ + m) := by
  let z := -(2 * (j * s.P + m * s.Q))
  have two : IntK 2 := by simpa using IntK.natCast 2
  have hz : IntK z := (two.mul ((hj.mul hs.int_P).add (hm.mul hs.int_Q))).neg
  have ht : Low (s.fy (3 * s.ν)) (s.test a b z) := by
    by_cases g : a ≠ 0 ∨ b ≠ 0
    · obtain ⟨hne, p⟩ := hs.gap a b z ha hb hz g pa pb
      dprice s.weight_pos [hne, p]
    push Not at g
    rcases g with ⟨rfl, rfl⟩
    have h0 : j * s.P + m * s.Q ≠ 0 := by simpa using h
    rw [test, zero_mul, zero_mul, mul_zero, add_zero, mul_zero, zero_sub]
    have hzne : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) h0)
    dprice s.weight_pos [integer_low hz hzne]
  have q := hs.Q_pos.ne'
  rw [show s.τ * (a * s.fast) + b * s.Ω + j * s.Φ + m = s.test a b z / (2 * s.Q) + j * s.detune by
    unfold test z detune
    field_simp
    ring]
  apply Low.add
  · dprice s.weight_pos [ht, show 2 * s.Q ≠ 0 from mul_ne_zero (by norm_num) q, hs.Q_price]
  · dprice s.weight_pos [pj, hs.detune_price]

private theorem left_ne (hs : s.Valid) {j m : K}
    (h : j ≠ 0 ∨ m ≠ 0) (e : j * s.P + m * s.Q = 0) : j ≠ 0 := by
  rintro rfl
  rw [zero_mul, zero_add] at e
  have := (mul_eq_zero.mp e).resolve_right hs.Q_pos.ne'
  simp [this] at h

theorem smallDivisor
    (hs : s.Valid) {a b j m : K}
    (ha : IntK a) (hb : IntK b) (hj : IntK j) (hm : IntK m)
    (pa : Price (s.fy (-(100 * s.b'))) a)
    (pb : Price (s.fy (-(100 * s.b'))) b)
    (pj : Price (-(s.ny (s.v 230.449))) j)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ j ≠ 0 ∨ m ≠ 0) :
    Low (s.ny s.D₀) (s.τ * (a * s.fast) + b * s.Ω + j * s.Φ + m) := by
  by_cases e : a ≠ 0 ∨ b ≠ 0 ∨ j * s.P + m * s.Q ≠ 0
  · dprice s.weight_pos [hs.smallDivisor' ha hb hj hm pa pb pj e]
  push Not at e
  rcases e with ⟨rfl, rfl, e⟩
  have jn := hs.left_ne (by simpa using h) e
  have hdiv : j * s.Φ + m = j * s.detune := by
    have q := hs.Q_pos.ne'
    unfold detune
    field_simp
    linear_combination e
  simp only [zero_mul, mul_zero, zero_add, hdiv]
  dprice s.weight_pos [integer_low hj jn, hs.detune_ne, hs.detune_inv_price]

/-- At pure resonance with the rational test rotation, a nonzero index
must pay for at least the denominator. -/
theorem rational_low (hs : s.Valid) {j m : K} (hj : IntK j) (hm : IntK m)
    (h : j ≠ 0 ∨ m ≠ 0) (e : j * s.P + m * s.Q = 0) : Low (s.fy (-s.ν)) j := by
  have nj := hs.left_ne h e
  obtain ⟨u, v, hu, hv, bez⟩ := hs.bezout
  have e' : j = (v * j - u * m) * s.Q := by
    linear_combination u * e - j * bez
  have hn : v * j - u * m ≠ 0 := fun hn ↦ nj (e'.trans (by rw [hn, zero_mul]))
  rw [e']
  dprice s.weight_pos [integer_low ((hv.mul hj).sub (hu.mul hm)) hn, hs.Q_pos.ne', hs.Q_inv_price]

/-- Better bound in the common case of short rotation combinations. -/
theorem smallDivisor_short
    (hs : s.Valid) {a b j m : K}
    (ha : IntK a) (hb : IntK b) (hj : IntK j) (hm : IntK m)
    (pa : Price (s.fy (-(100 * s.b'))) a)
    (pb : Price (s.fy (-(100 * s.b'))) b)
    (pj : Price 0 j)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ j ≠ 0 ∨ m ≠ 0) :
    Low (s.fy (4 * s.ν)) (s.τ * (a * s.fast) + b * s.Ω + j * s.Φ + m) := by
  refine hs.smallDivisor' ha hb hj hm pa pb (by dprice s.weight_pos [pj]) ?_
  by_contra! e
  rcases e with ⟨rfl, rfl, e⟩
  exact hs.rational_low hj hm (by simpa using h) e (by dprice s.weight_pos [pj])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid
