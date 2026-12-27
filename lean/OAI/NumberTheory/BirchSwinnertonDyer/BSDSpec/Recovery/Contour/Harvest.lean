module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Fee

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

variable {B : ℝ} {J : ℝ → ℂ} {H : FilterOp}
variable (hB : 100 ≤ B) (e : Enhance (B/8) 2 J H) (d Y : ℝ)

include hB in
private theorem sinc_bound (x s : ℝ) (hx : |d|+1/10 ≤ x) (hs : x ≤ |s|+|d|) :
    |Real.sinc (B/1000*s)| ≤ 10^5 * Real.exp (|d|/8) / (B*(4+x)) := by
  have hb : 0 < B := by linarith
  have hx' : 0 < x := by linarith [abs_nonneg d]
  have hs' : 1/10 ≤ |s| := by linarith
  have hs0 : 0 < |s| := by linarith
  refine (sinc_abs_le (mul_ne_zero (by positivity) (abs_pos.mp hs0))).trans ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < B/1000)]
  field_simp
  nlinarith [Real.add_one_le_exp (|d|/8), abs_nonneg d]

private def charge (B d : ℝ) := 10^39 * Real.exp |d| / B^4

include hB e

private theorem wave_bound (x s : ℝ) (hx : |d|+1/10 ≤ x) (hs : x ≤ |s|+|d|) :
    ‖wave B J s‖ ≤ charge B d * (Real.exp (-x/2) / (4+x)^3) := by
  have hb : 0 < B := by linarith
  have hx' : 0 < x := by linarith [abs_nonneg d]
  calc
    _ ≤ 27000 * Real.exp (|d|/2 + -x/2) * (10^5 * Real.exp (|d|/8) / (B*(4+x)))^4 * 2 := by
      rw [wave, norm_mul, norm_mul, norm_pow, norm_real, norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
      · refine (f_decay s).trans ?_; gcongr; linarith
      · exact sinc_bound hB d x s hx hs
      · exact e.bound _
    _ ≤ _ := by
      have he : Real.exp |d| = Real.exp (|d|/2) * Real.exp (|d|/8)^4 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      rw [Real.exp_add, charge, he]
      field_simp
      linarith

private theorem fee_bound {a} (ha : Small a) {n}
    (hn : 2 ≤ n → |d|+1/10 ≤ tick n)
    (s : ℝ) (hs : |s| = tick n) :
    ‖a n * back (pulse B H d Y) s‖ ≤ charge B d * fee a n := by
  by_cases h : 2 ≤ n
  · rw [back_pulse e, norm_mul,norm_mul,norm_exp, show (-I*Y*s).re = 0 by simp,
      Real.exp_zero,one_mul,norm_real,Real.norm_eq_abs]
    have hx : tick n ≤ |s-d|+|d| := by simpa [hs] using abs_add_le (s-d) d
    refine (mul_le_mul_of_nonneg_left (wave_bound hB e d _ _ (hn h) hx)
      (abs_nonneg _)).trans_eq ?_
    unfold fee; ring
  · simp [fee, ha.zero n h]

private theorem fees_summable {a} (ha : Small a)
    {s : ℕ → ℝ} (hs : ∀ n, |s n| = tick n) :
    Summable (fun n => a n * back (pulse B H d Y) (s n)) := by
  have ht : Tendsto tick atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (ha.paid.1.mul_left (charge B d)).of_norm_bounded_eventually_nat ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (|d|+1/10))] with n hn
  exact fee_bound hB e d Y ha (fun _ => hn) _ (hs n)

omit hB in
private theorem tone_eq (a) :
    tone a (wave B J) d Y = (fun n =>
      a n * back (pulse B H d Y) (tick n) +
      a n * back (pulse B H d Y) (-tick n)) := by
  funext n
  simp [tone, back_pulse e,tick,mul_add]

private theorem complete {N m a D} (b : Book N m a D) :
    Summable (tone a (wave B J) d Y) ∧
      HasSum (fun τ => m τ * row B H d (τ-Y))
        (archTerm (row B H d) Y + Real.log N * wave B J (-d) + ∑' n, tone a (wave B J) d Y n) := by
  have hp := fees_summable hB e d Y b.weil (s := tick) (fun n => abs_of_nonneg (tick_nonneg n))
  have hm := fees_summable hB e d Y b.weil (s := fun n => -tick n)
    (fun n => by rw [abs_neg,abs_of_nonneg (tick_nonneg n)])
  rw [tone_eq e]
  refine ⟨hp.add hm, ?_⟩
  have h := b.formula (pulse_fine e d Y) (hp.add hm)
  simp_rw [pulse_laplace e] at h
  rw [← integral_add_left_eq_self _ Y, back_pulse e] at h
  simpa [pulse_axis,-ofReal_add,archTerm] using h

omit hB e

theorem Book.harvest {N m a D} (b : Book N m a D) : Report N m a where
  mult := b.mult
  poisson := b.density
  full hB e d Y := complete hB e d Y b
  cutoff {B J H} hB e d Y S hS := by
    obtain ⟨hs,ht⟩ := complete hB e d Y b
    obtain ⟨hf,hf'⟩ := Small.paid b.weil
    rw [ht.tsum_eq, ← hs.sum_add_tsum_subtype_compl S, ← add_assoc, add_sub_cancel_left]
    let T := (S:Set ℕ)ᶜ
    have hp : 0 ≤ charge B d := by unfold charge; positivity
    calc
      _ ≤ (2 * charge B d) * (∑' n : T, fee a n) := by
        refine (hs.subtype T).hasSum.norm_le_of_bounded
          ((hf.subtype T).hasSum.mul_left _) (fun n => ?_)
        have h := fee_bound hB e d Y b.weil (n := n.val) (fun hn => hS n hn n.prop)
        dsimp
        rw [tone_eq e, mul_assoc, two_mul]
        exact (norm_add_le ..).trans (add_le_add (h _ (abs_of_nonneg (tick_nonneg n)))
          (h _ (by rw [abs_neg,abs_of_nonneg (tick_nonneg n)])))
      _ ≤ (2 * charge B d) * 1 := mul_le_mul_of_nonneg_left
        ((hf.tsum_subtype_le _ T (fee_nonneg a)).trans hf') (by positivity)
      _ ≤ _ := by
        rw [mul_one, charge, ← mul_div_assoc, ← mul_assoc]
        gcongr; norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
