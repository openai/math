module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Crossing
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Choosing the high and low bands
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


/-- Each window is narrow in log-prime. -/
structure Compass (tr : Trip) (L : ℝ) where
  b : ℝ
  len : ℝ
  bp : 0 < b
  lp : 0 < len
  short : len < L
  cost : b * len = tr.m
  left : ℕ → ℝ
  far : Tendsto left tr.u.f atTop
  band (i) (p) : p ∈ (tr.w i).s → logPrime p ∈ Set.Icc (left i) (left i + len)
  dur (i) (p) : p ∈ (tr.w i).s → (tr.w i).d p = b * (logPrime p / (p : ℕ))

/-- A pair of boxes. Low box translates down. -/
structure Banks (tr : Trip) (L : ℝ) where
  high : Box L
  low : Box L
  step : ℕ → ℝ
  far : Tendsto step tr.u.f atBot
  reach (i) (p) : p ∈ (tr.w i).s →
    Reach p (low.shift (step i)) high ((tr.w i).d p)

namespace Compass

variable {tr : Trip} {L : ℝ} (c : Compass tr L)

private lemma reach (s r : Box L) (s0 : s.band.lo = 0) (age : r.age - s.age = c.b)
    (base : r.band.lo = -c.len) (top : r.band.hi = s.band.hi)
    (i : ℕ) (p) (h : p ∈ (tr.w i).s) :
    Reach p (r.shift (-c.left i)) s ((tr.w i).d p) := by
  obtain ⟨lo, hi⟩ := c.band i p h
  let a := r.withBand (s.band.shift (-logPrime p))
  refine ⟨a, ⟨?_, le_rfl⟩, ?_, ?_, neg_nonpos.mpr ((tr.w i).pos p).le, ?_⟩
  · change r.band.lo + -c.left i ≤ s.band.lo + -logPrime p ∧
        s.band.hi + -logPrime p ≤ r.band.hi + -c.left i
    constructor <;> linarith
  · rw [Int.cast_one, one_mul]
    change _ = (s.band.shift _).shift _
    rw [← FBand.shift_add, neg_add_cancel, FBand.shift_zero]
  · show _ < r.age
    linarith [c.bp]
  rw [crossDepth, c.dur i p h]
  change _ ≤ (r.age - s.age) * logPrime p *
    min (Real.exp (s.band.lo + -logPrime p)) (Real.exp s.band.lo)
  rw [age, s0, zero_add, min_eq_left, Real.exp_neg, exp_logPrime]
  · exact le_of_eq (by ring)
  · exact Real.exp_le_exp.mpr (by linarith [tapeBandwidth_lt_logPrime p])

private lemma tiny {ε : ℝ} (he : 0 < ε) :
    ∃ a > 0, a + c.len < L ∧
      Real.exp a * ((a + c.b) * (a + c.len)) < tr.m * (1 + ε) := by
  let f (a : ℝ) := Real.exp a * ((a + c.b) * (a + c.len))
  have f0 : f 0 < tr.m * (1 + ε) := by
    simp only [f, Real.exp_zero, zero_add, one_mul, c.cost]
    nlinarith [tr.pos]
  have g : ContinuousAt f 0 := by unfold f; fun_prop
  have t : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := g.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a, ha, small, ok⟩ := ((self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0) |>
    eventually_mem_set.mpr).and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (sub_pos.mpr c.short))).and (t.eventually (gt_mem_nhds f0)))).exists
  exact ⟨a, ha, lt_sub_iff_add_lt.mp small, ok⟩

include c in
lemma banks {ε : ℝ} (he : 0 < ε) :
    ∃ k : Banks tr L, k.high.moment * k.low.mass < k.high.mass * (tr.m * (1 + ε)) := by
  obtain ⟨a, ha, haL, bd⟩ := tiny c he
  have lp := c.lp
  let s : Box L := ⟨⟨0, a, ha, by linarith⟩, a, ha⟩
  let r : Box L := ⟨⟨-c.len, a, by linarith, by linarith⟩, a+c.b, add_pos ha c.bp⟩
  refine ⟨⟨s, r, _, tendsto_neg_atBot_iff.mpr c.far,
    reach c s r rfl (show a+c.b-a = _ by ring) rfl rfl⟩, ?_⟩
  have m : s.moment ≤ s.mass * Real.exp a := by
    change a * (Real.exp a - Real.exp 0) ≤ a * (a - 0) * _
    rw [Real.exp_zero, sub_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have e : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le]
  change s.moment * r.mass < s.mass * _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right m r.mass_pos.le)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ s.mass_pos
  change _ * ((a + c.b) * (a - -c.len)) < _
  rwa [sub_neg_eq_add]

end Compass

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
