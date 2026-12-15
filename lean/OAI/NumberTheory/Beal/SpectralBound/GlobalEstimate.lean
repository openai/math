module

public import OAI.NumberTheory.Beal.SpectralBound.Comparison
import OAI.NumberTheory.Beal.SpectralBound.TotalCost
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Rate.Tactic

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration Weighted
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} (z : Scene s)

private theorem eventually_ready :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        ∀ {m : ℕ}, 0 < m → z.M ∣ m → Ready z S m (g.r 500000) := by
  filter_upwards [Rate.big_r z.U, Rate.big_r z.low, Rate.big_r (2 / s.band.lo)] with
    g hU hlow hfar q A _ S ε hr m hm hM
  exact {
    q_pos := by rates [hr.q_lo]
    m_pos := hm
    dvd := hM
    basal x := (hr.d_bounds x).1
    top x := by rates [hr.d_bounds x, hr.top]
    ceil x := by rates [hr.d_bounds x]
    len := hr.len
    low_le := by rates [hr.top]
    far_le := by rates [hr.top] }

private theorem eventually_margin (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε →
        margin S g ∈ Set.Icc 0 (g.r (-150000)) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_n (Module.finrank ℚ K)] with g hcard hrank q A _ _ S ε hr
  unfold margin
  constructor <;> rates [hr.top, hr.eta, S.h_nonneg, hr.h_le]

/-- Logarithmic resonance range. -/
private def rangeOf (g : Rate) :=
  Echo.primes (g.r 48000) (g.r 71000)

private theorem eventually_disjoint :
    ∀ᶠ g : Rate in atTop, Disjoint z.small (overPrimes K (rangeOf g)) := by
  simp only [Finset.disjoint_left, mem_overPrimes]
  refine z.small.eventually_all.mpr fun v _ => ?_
  filter_upwards [Rate.big_r (log v.resPrime.val)] with g h hv
  have hlo := (Echo.mem_primes.mp hv).1
  exact not_lt.mpr (hlo.trans h) (by rates)

private theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, Echo.Clear (g.r 48000) (g.r (-1000000)) := by
  obtain ⟨c,hc,h⟩ := Echo.eventually_clear hp
  filter_upwards [(Rate.tendsto_atTop (k := 48000) (by decide)).eventually h,
    Rate.small hc] with g hg hc'
  exact hg _ (by rates)

private theorem eventually_solvent (hp : PrimeEstimate.Result) (s : Input K) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, g.r (-1) ≤ ε → S.Regular g ε →
        backlog S - ε ≤ ∑ p ∈ rangeOf g, (S.rebate p - margin S g * Echo.depth s.band p) := by
  filter_upwards [eventually_clear hp, eventually_margin s, Rate.both s.band.pos,
    Rate.both s.band.hi_pos, Rate.big_r s.band.len, Rate.both s.band.width_pos] with
    g hc hm hlo hhi hlen hw q A _ _ S ε hε hr
  have hm' := hm S hr
  have hd := hc.sum_depth s.band (w := g.r 71000) (by rates)
  have herr :
      4 * s.band.width * g.r (-1000000) * S.h +
        margin S g * (∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), Echo.depth s.band p) ≤ ε := by
    rates [hr.h_le]
  have hr' := hr.sum_rebate hc (w := g.r 71000) (by rates) (by rates)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, backlog, rangeOf]
  linear_combination hr' + herr

variable [IsGalois ℚ K]

private theorem eventually_balanced (hp : PrimeEstimate.Result) :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, ε ∈ Set.Icc (g.r (-1)) 1 → S.Regular g ε →
        Balanced z S g ε := by
  have hchange : ∀ᶠ g : Rate in atTop, ∀ v ∈ z.small, |z.change v| ≤ g.r 1 :=
    z.small.eventually_all.mpr fun v _ => Rate.big_r _
  filter_upwards [State.eventually_old_fee s, State.eventually_fee s,
    eventually_margin s, Rate.both z.low_pos, hchange, eventually_disjoint z,
    eventually_solvent hp s] with g hold hfee hm hlow hc hd hs q A _ _ S ε hε hr
  exact {
    oldFee := (hold S hr hε.2).trans (by rates)
    fee := (hfee S hr hε.2).trans (by gcongr; rates)
    low v hv := by rates [hm S hr, hr.top, hc v hv]
    solvency := ⟨rangeOf g, hd, hs S hε.1 hr⟩ }

theorem bound (hp : PrimeEstimate.Result) {C : TestPrice K}
    (hwarm : Source s C) (hcold : Calibrated s C) : s.Bound := by
  obtain ⟨z,hz⟩ := hwarm
  rw [bound_iff]
  have hlim : Tendsto (fun r : Rate => targetR s + z.penalty * r.r (-500))
      atTop (nhds (targetR s)) := by
    simpa using tendsto_const_nhds (x := targetR s) |>.add
      ((Rate.tendsto_zero (k := -500) (by decide)).const_mul z.penalty)
  apply ge_of_tendsto hlim
  filter_upwards [hcold z.U z.t z.width_lt z.t_lt z.flag_lt z.flag_add_lt
    z.small z.M z.M_pos] with r hr
  obtain ⟨g, ⟨q,A,_,_,S,m,hm,hM,hgood⟩, hε,hrdy,hbal⟩ :=
    (hr.and ((Rate.small (r.r_pos (-500))).and
      ((eventually_ready z).and (eventually_balanced z hp)))).exists
  have hready := hrdy S hgood.toRegular hm hM
  obtain ⟨W,hrecord⟩ := hz S m _ hready
  have h : Settled z S g (r.r (-500)) m C W :=
    ⟨hready, hrecord, hgood, hbal S ⟨hε, by rates r⟩ hgood.toRegular⟩
  exact h.bound

end OAI.NumberTheory.Beal.SpectralBound
