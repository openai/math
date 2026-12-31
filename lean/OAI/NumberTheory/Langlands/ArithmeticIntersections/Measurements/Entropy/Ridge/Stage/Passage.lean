module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

/-!
# Local price estimates for riding the ridge

Reassemble a full band from two halves. Compare a single length
with a short interval of lengths via corrected monotonicity.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Real (log)

/-- Room for a whole octave-wide sector. -/
@[expose] public def octave (p : Stage) (base : ℕ) := p.room base (p.block base)

variable (p : Stage) (base : ℕ)

/-- Cut a band into two subbands. Reassembling controls price at cost
`d*log 2` per join in entropy; change in price coefficient against the
subbands paid for by doubling their budgets. -/
theorem cut_band (x y : ℝ) (hx : -4 ≤ x) (hy : x < y) (hz : y < x+p.t) :
    p.price base (p.block base) x ≤ 110*p.q +
      2 * (p.octave base).B p.q x y p.N p.s +
      2 * (p.octave base).B p.q y (x+p.t) p.N p.s := by
  let z := x+p.t
  let r := p.octave base
  have h := hy.trans hz
  obtain ⟨U, hu, cu⟩ := r.near_B p.hq hy p.hN p.s zero_lt_one
  obtain ⟨V, hv, cv⟩ := r.near_B p.hq hz p.hN p.s zero_lt_one
  obtain ⟨X, hX, ent, ht⟩ := r.S.join (r.valid p.hq hy p.hN)
    (r.freq_mono p.hq hz) hu hv (one_div_pos.mpr r.hu)
  have := p.s0
  have := r.hu
  have := r.dp

  have debit {a b c : ℝ} (hc : c ≤ 100) (hab : a < b) (hL : b-a ≤ p.t)
      {Y} (hY : r.packet p.q a b p.N Y) :
      c * (r.d * log p.N - Y.entropy) ≤
        r.F p.q a b p.N Y p.s + 100*p.q*(b-a) := by
    have hD := r.D_nonneg p.hq hab p.hN (.inl rfl) (hL.trans p.t_log) p.dvd hY
    have hs := hc.trans p.sh
    unfold Room.F
    calc
      _ = c * r.D p.q a b p.N Y + c * (p.q * (b-a)) := by unfold Room.D; ring
      _ ≤ _ := by
        linear_combination r.harvest p.hq hab p.hN hY +
          (r.D p.q a b p.N Y) * hs + (p.q*(b-a)) * hc
  have e : r.p x y + r.p y z = r.p x z := by unfold Room.p; ring
  rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr p.hN).ne'] at ent
  have := r.p_nonneg h
  have overhead : (r.p x z + p.s)*r.d*log 2 ≤ 2*p.q := by
    have rp := (r.p_le (y := z) hx).trans p.sh
    have h₂ : log 2 ≤ 1 := by linarith [log2_hi]
    have hr : p.s*r.d ≤ p.q := p.sd_le
    linear_combination ((r.p x z + p.s)*r.d)*h₂ + r.d*rp + 2*hr
  refine le_trans (r.B_le p.hq h p.hN p.s0.le hX) ?_

  calc
    _ ≤ r.F p.q x y p.N U p.s + r.F p.q y z p.N V p.s +
        r.p x y * (r.d * log p.N - V.entropy) +
        r.p y z * (r.d * log p.N - U.entropy) +
        (r.p x z + p.s)*r.d*log 2 + 1 := by
      unfold Room.F Room.D
      linear_combination r.u * ht + mul_div_cancel₀ 1 r.hu.ne' +
        (r.p x z + p.s) * ent + (U.entropy + V.entropy - r.d*log p.N) * e
    _ ≤ _ := by
      have a := debit (r.p_le (y := y) hx) hz (by linarith only [hy]) hv
      have b := debit (r.p_le (y := z) (hx.trans hy.le)) hy (by linarith only [hz]) hu
      unfold z at *
      have ht' : p.t ≤ 1 := by linarith only [p.t_hi]
      linear_combination a + b + 2*cu + 2*cv + overhead + (100*p.q)*ht' + 8*p.q1


/-- Integrated price at fixed band center. -/
@[expose] public def cum (c T : ℝ) := (p.octave base).J p.q c T p.N p.s

open MeasureTheory Set intervalIntegral

theorem cum_zero (c) : p.cum base c 0 = 0 := by simp [cum, Room.J]


private theorem le_cum {c A a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (h : ∀ t, a < t → t < b →
      A ≤ (p.octave base).B p.q (c-t/2) (c+t/2) p.N p.s) :
    (b-a)*A ≤ p.cum base c b - p.cum base c a := by
  have hi {x y} := (p.octave base).integrable (a := x) (b := y) (z := c) p.hq p.hN p.s0.le
  unfold cum Room.J
  rw [← integral_add_adjacent_intervals (hi (x:=0) (y:=a)) hi, add_sub_cancel_left]
  have := integral_mono_on_of_le_Ioo hb intervalIntegrable_const hi
    (fun t ht => (h t ht.1 ht.2).trans_eq (ite_eq_left (ha.trans_lt ht.1)).symm)
  simpa using this

theorem cum_mono {c a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (ht : b ≤ 0.60) :
    p.cum base c a ≤ p.cum base c b := by
  rw [← sub_nonneg, ← mul_zero (b-a)]
  refine p.le_cum base ha hb (fun t t₁ t₂ => ?_)
  exact (p.octave base).B_nonneg p.hq (by linarith) p.hN (.inl rfl)
    (by norm_num; linarith [log2_lo]) p.dvd p.s0.le

theorem cum_bound {c T : ℝ} (hc : |c| ≤ 3) (hT : 0 ≤ T) (ht : T ≤ 0.60) :
    0 ≤ p.cum base c T ∧ p.cum base c T ≤ 400*p.H*p.q :=
  ⟨(p.cum_zero base c).symm.trans_le (p.cum_mono base le_rfl hT ht),
    (p.cum_mono base hT ht le_rfl).trans
      (p.ints _ rfl rfl (p.z_double base) hc)⟩

/-- Sampling an interval of lengths from below, for a band
with given center `c` and length `a`. -/
theorem sample (x y c a : ℝ) (hc : c = (x+y)/2) (ha : a = y-x)
    (hx : -3 ≤ x) (hy : x < y) :
    2*p.δ*((p.octave base).B p.q x y p.N p.s - p.q) ≤
      p.cum base c (a+2*p.δ) - p.cum base c a := by
  conv_lhs => lhs; rw [← add_sub_cancel_left a (2*p.δ)]
  have := p.δ0
  refine p.le_cum base (by linarith) (by linarith) ?_
  intro t ht₁ ht₂
  let e := (t-a)/2
  have e0 : 0 ≤ e := by unfold e; linarith
  have e1 : e ≤ p.δ := by unfold e; linarith
  let r := p.octave base
  have move := r.B_sub_le p.hq hy p.hN (sub_le_self x e0) (le_add_of_nonneg_right e0) p.s0.le
  have ex := r.expand_mul (by linarith [p.small, p.ℓ_hi] : -4 ≤ x-e) (by linarith : -4 ≤ y) e0
  have := p.s0
  have := p.W0
  rw [show c-t/2=x-e by unfold e; linarith, show c+t/2=y+e by unfold e; linarith]
  linear_combination move + log p.N * ex + (200*log p.N + 2*p.s*p.q) * e1 +
    (200*p.δ)*p.Wle + (p.q:ℝ)*p.precision

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
