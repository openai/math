module

public import OAI.NumberTheory.Langlands.Degree.BidTilt
public import OAI.NumberTheory.Langlands.Degree.HNDefs
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Winners for fees from degree

Against a target, the tilted HN optimizers also give a strategy for the
smoothed game. They have finite degree, come back to the target at high
price (under density), and determine fees through their ranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open Real (exp log)
open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  (D : Degree L)

def winTilt (t : ℝ) (x : L) : CutTilt L :=
  [(⟨exp t, Real.exp_nonneg _⟩, x)]

def win (t : ℝ) (x : L) (r : ℝ) : L :=
  (D + (winTilt t x).degree).hn.ge (r * exp t)

lemma bid_win_exact (t : ℝ) (x : L) (r : ℝ) :
    D.Bid t r x (D.win t x r)
      ((1-r) * rk x - (D + (winTilt t x).degree).profit (r * exp t) / exp t) :=
  D.bid_of_tilt t r x _ (net_hn_ge ..)

lemma levy_eq_profit (t : ℝ) (x : L) :
    D.levy t x =
      2 * ((1-1/2) * rk x - (D + (winTilt (t + log 2) x).degree).profit
        (1/2 * exp (t + log 2)) / exp (t + log 2)) :=
  (D.bid_win_exact (t + log 2) x (1/2)).levy_half

lemma bid_win (t : ℝ) (x : L) (r : ℝ) :
    ∃ k, D.Bid t r x (D.win t x r) k :=
  ⟨_, D.bid_win_exact t x r⟩

lemma win_ne_bot (t : ℝ) (x : L) (r : ℝ) : D (D.win t x r) ≠ ⊥ :=
  let ⟨_,hb⟩ := D.bid_win t x r
  hb.ne_bot


variable (h : ∀ x, D x ≤ 0) (ht : D ⊤ = 0)

lemma strategy (t : ℝ) (x : L) :
    (D.fee h ht t).Strategy x (D.win t x) where
  near r hr := by
    obtain ⟨_,hb⟩ := D.bid_win t x r
    exact hb.near h ht hr
  leftCont r _ ε hε := by
    have hr : Tendsto (· * exp t) (𝓝[<] r) (𝓝[<] (r * exp t)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _)
        ((show ∀ᶠ s in 𝓝[<] r, s < r from self_mem_nhdsWithin).mono
          fun _ ha ↦ mul_lt_mul_of_pos_right ha (Real.exp_pos t))
    let := Ranked.metricSpace L
    have hw : Tendsto (D.win t x) (𝓝[<] r) (𝓝 (D.win t x r)) :=
      ((D + (winTilt t x).degree).hn.tendsto_ge_left _).comp hr
    exact Metric.tendsto_nhds.mp hw ε hε

lemma quote (t : ℝ) (x : L) :
    D.levy t x =
      2 * (D.fee h ht (t + log 2)).pay (1/2) x (D.win (t + log 2) x (1/2)) :=
  let ⟨_,hb⟩ := D.bid_win (t + log 2) x (1/2)
  hb.quote h ht

lemma levy_win_bound (t s : ℝ) (x : L) :
    D.levy s (D.win (t + log 2) x (1/2)) ≤ exp (t - s) * D.levy t x :=
  let ⟨_,hb⟩ := D.bid_win (t + log 2) x (1/2)
  hb.bound s


include h ht

lemma levy_eq_mul {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M]
    (E : Degree M) (k : ∀ y, E y ≤ 0) (kt : E ⊤ = 0)
    {x : L} {y : M} {c : ℝ} (hc : 0 ≤ c) (e : rk x = rk y * c)
    (he : ∀ (t r : ℝ), r ∈ Set.Ioc 0 1 → rk (D.win t x r) = rk (E.win t y r) * c)
    (t : ℝ) :
    D.levy t x = E.levy t y * c := by
  rw [D.quote h ht, E.quote k kt, (D.strategy h ht ..).eq_mul (E.strategy k kt ..)
    hc e (he _) ⟨one_half_pos, (half_lt_self one_pos).le⟩, mul_assoc]

end OAI.NumberTheory.Langlands.Degree
