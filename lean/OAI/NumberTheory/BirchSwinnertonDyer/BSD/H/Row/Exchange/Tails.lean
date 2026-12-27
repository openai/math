module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange.Premium

/-!
# Control of powered tails
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

/-- Every order is integrable. -/
def Funded (f : ℝ → ℝ) : Prop := ∀ {p : ℝ}, 1 < p → Integrable (payout p f)

variable {p q : ℝ} {f g : ℝ → ℝ}

theorem moment_shift (hi : Integrable (payout p f)) (t)
    (he : ∀ x, premium g x = premium f (x+t)) :
    Integrable (payout p g) ∧ moment p g = exp (p*t) * moment p f := by
  have eq : payout p g = fun x => exp (p*t) * payout p f (x+t) := by
    funext x
    rw [payout, payout, he, ← mul_assoc, ticket, ticket, mul_left_comm (exp _), ← exp_add]
    ring_nf
  rw [moment, moment, eq, integral_const_mul, integral_add_right_eq_self]
  exact ⟨(hi.comp_add_right t).const_mul _, rfl⟩

theorem Profile.funded (hf : Profile f)
    (h : ∀ q : ℝ, 1 < q → ∃ k, ∀ x, premium f x ≤ k * exp (q * x)) :
    Funded f := by
  intro p hp
  have part (q : ℝ) (hq : 1 < q) (s : Set ℝ)
      (hi : IntegrableOn (fun x => exp ((q-p)*x)) s) : IntegrableOn (payout p f) s := by
    obtain ⟨k,hk⟩ := h q hq
    refine (hi.integrable.const_mul (p*(p-1)*k)).mono'
      (hf.continuous_payout p).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_of_nonneg (hf.payout_nonneg hp _)]
    exact (mul_le_mul_of_nonneg_left (hk x) (ticket_pos hp _).le).trans_eq (by
      rw [ticket, sub_mul, exp_sub, neg_mul, exp_neg]; ring)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a:= (0:ℝ))]
  exact (part (p+1) (by linarith) _ (integrableOn_exp_mul_Iic (by linarith) _)).union
    (part ((1+p)/2) (by linarith) _ (integrableOn_exp_mul_Ioi (by linarith) _))

private theorem tail_scale (hf : Profile f) (hp : 1 < p) (hq : (1+p)/2 ≤ q)
    (x y : ℝ) (h : (q-p)*x ≤ y) :
    payout p f x ≤ (exp y * 4) * payout q f x := by
  have hq1 : 1 < q := by linarith
  rw [payout, payout, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf.premium_nonneg _)
  calc
    _ ≤ (2*q) * (2*(q-1)) * exp (y + -q*x) := by
      unfold ticket
      gcongr <;> linarith
    _ = _ := by rw [ticket, exp_add]; ring

/-- Powered tails: with at-most-exponential bounds on surrounding moments,
a global ceiling on the payout density yields a bound losing only a
linear prefactor against the same rate. -/
theorem linear_envelope (hp : 1 < p) {d : ℝ} (hd : 0 < d)
    (rates : ℝ → ℝ) (hr : ∀ q, 1 < q → 0 ≤ rates q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : ℝ → ℝ), Profile f → Funded f →
      (∀ q, 1 < q → moment q f ≤ rates q ^ n) →
      (∀ x, premium f x ≤ d ^ n * exp (p*x) / p) →
      moment p f ≤ (C*n + 8) * d^n := by
  let δ := (p-1)/2
  have hdlt : 0 < δ := by unfold δ; linarith
  have hlo : (1+p)/2 ≤ p-δ := by unfold δ; linarith
  have hhi : (1+p)/2 ≤ p+δ := by linarith
  have hm : 1 < p-δ := by linarith
  have hp' : 1 < p+δ := by linarith
  have pick q : ∀ᶠ L in atTop, exp (-δ*L) * rates q ≤ d := by
    have := ((tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hdlt))).mul_const (rates q))
    rw [zero_mul] at this
    exact this.eventually (ge_mem_nhds hd)
  obtain ⟨L,hL,hl,hg⟩ := ((eventually_ge_atTop (0:ℝ)).and ((pick (p-δ)).and (pick (p+δ)))).exists
  have hp0 : 0 < p-1 := by linarith
  refine ⟨2*L*(p-1), by positivity, ?_⟩
  intro n f hf hfin hrates hmoves
  let a := exp (-δ*L*(n:ℝ)) * 4
  let main := (Icc (-(L*n)) (L*n)).indicator (fun _ => (p-1)*d^n)
  have i : Integrable main := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const isCompact_Icc.measure_ne_top)
  have ha : 0 ≤ a := by unfold a; positivity
  have charge x :
      payout p f x ≤ main x + a * payout (p-δ) f x + a * payout (p+δ) f x := by
    have h₀ := mul_nonneg ha (hf.payout_nonneg hm x)
    have h₁ := mul_nonneg ha (hf.payout_nonneg hp' x)
    unfold main
    by_cases h : x ∈ Icc (-(L*(n:ℝ))) (L*n)
    · rw [indicator_of_mem h]
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ h₀) h₁
      exact (mul_le_mul_of_nonneg_left (hmoves x) (ticket_pos hp x).le).trans_eq (by
        rw [ticket, neg_mul, exp_neg]; field_simp)
    rw [indicator_of_notMem h, zero_add]
    rcases lt_or_ge (L*n) x with k|k
    · exact le_add_of_le_of_nonneg (tail_scale hf hp hlo _ _ (by
        linarith [mul_le_mul_of_nonneg_left k.le hdlt.le])) h₁
    · have z : x < -(L*n) := lt_of_not_ge fun hx => h ⟨hx,k⟩
      exact le_add_of_nonneg_of_le h₀ (tail_scale hf hp hhi _ _ (by
        linarith [mul_le_mul_of_nonneg_left z.le hdlt.le]))
  have fee q (hq : 1 < q) (k : exp (-δ*L) * rates q ≤ d) :
      a * moment q f ≤ d^n * 4 := by
    apply (mul_le_mul_of_nonneg_left (hrates q hq) ha).trans
    unfold a
    rw [mul_comm _ (n:ℝ), exp_nat_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (hr q hq)) k _) (by norm_num)
  have il := (hfin hm).const_mul a
  have ih := (hfin hp').const_mul a
  have estimate : moment p f ≤ ∫ x, main x + a * payout (p-δ) f x + a * payout (p+δ) f x :=
    integral_mono (hfin hp) ((i.add il).add ih) charge
  have k : Integrable (fun x => main x + a * payout (p-δ) f x) := i.add il
  rw [integral_add k ih, integral_add i il, integral_const_mul, integral_const_mul] at estimate
  apply (estimate.trans (add_le_add (add_le_add_right (fee _ hm hl) _) (fee _ hp' hg))).trans_eq
  unfold main
  rw [integral_indicator_const _ measurableSet_Icc, volume_real_Icc,
    max_eq_left (by rw [sub_neg_eq_add]; positivity), smul_eq_mul]
  ring

/-- Binomial amplification with a linear envelope. Think triangular
packet repeated k times tensored with D repeated j times. -/
theorem amplify {u d e C : ℝ} (hd : 0 < d) (he : 0 ≤ e) (hC : 0 ≤ C)
    (m : ℕ → ℕ → ℝ)
    (low : ∀ k, u^k ≤ m k 0)
    (seed : ∀ j : ℕ, m 0 j ≤ (C*j + 8) * d^j)
    (step : ∀ k j, m (k+1) j ≤ m k (j+1) + e * m k j) :
    u ≤ d + e := by
  have h : ∀ k j : ℕ, m k j ≤ (C*(k+j) + 8) * d^j * (d+e)^k := by
    intro k
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      intro j
      have hk : m k j ≤ (C*(k + (j+1)) + 8) * d^j * (d+e)^k := by
        apply (ih j).trans
        gcongr; linarith
      apply ((step k j).trans (add_le_add (ih (j+1)) (mul_le_mul_of_nonneg_left hk he))).trans_eq
      push_cast
      rw [pow_succ, pow_succ]
      ring
  by_contra! hu
  let r := u / (d+e)
  have hr : 1 < r := (one_lt_div (by positivity)).mpr hu
  have t := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul C).add
    ((tendsto_pow_const_div_const_pow_of_one_lt 0 hr).const_mul 8)
  simp only [pow_one, pow_zero, ← mul_div_assoc, mul_one, ← add_div,
    mul_zero, add_zero] at t
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds zero_lt_one)).exists
  have hr0 : 0 < r := zero_lt_one.trans hr
  have k' := (div_lt_one (by positivity : 0 < r^k)).mp hk
  rw [show r = u / (d+e) from rfl, div_pow, lt_div_iff₀ (by positivity)] at k'
  exact k'.not_ge (by simpa using (low k).trans (h k 0))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
