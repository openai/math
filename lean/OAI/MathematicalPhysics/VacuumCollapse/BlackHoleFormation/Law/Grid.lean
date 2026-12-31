module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StepScale
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Common grid of the measurements; transfer of limit points
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

-- extracted from InversionProof (181) and generalized (101)

set_option autoImplicit false

open Filter Asymptotics Real
open scoped Topology
noncomputable section

variable {a c γ τ : ℝ} {B : ℕ → ℝ} {x z f peak : ℝ → ℝ}

private lemma visits_of_inverse {n : ℝ → ℕ} {g : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hg : Tendsto g atTop atTop) (h : ∀ᶠ k in atTop, n (g k) = k) :
    map n atTop = atTop := by
  refine le_antisymm hn fun _ hs => ?_
  exact ((hg.eventually (mem_map.mp hs)).and h).mono fun k ⟨hk, e⟩ => e ▸ hk

/-! ### Peak -/

-- Last index whose (shifted) cost fits in d.

public lemma PositiveSteps.inverse (h : PositiveSteps B) (C : ℝ) :
    ∃ (n : ℝ → ℕ) (U : ℝ), map n atTop = atTop ∧
      ∀ᶠ d in atTop, C ≤ d - B (n d) ∧ d - B (n d) ≤ U := by
  let g i := B i + C
  have hg : Tendsto g atTop atTop := tendsto_atTop_add_const_right _ _ h.tendsto
  let S d := {i | g i ≤ d}
  have bd d : BddAbove (S d) := by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hg.eventually (eventually_gt_atTop d))
    exact ⟨k, fun i hi => le_of_not_gt fun h => (hk i h.le).not_ge hi⟩
  let n d := sSup (S d)
  have hn : Tendsto n atTop atTop := tendsto_atTop.2 fun i =>
    (eventually_ge_atTop (g i)).mono fun d hd => le_csSup (bd d) hd
  obtain ⟨c, hc, K, step⟩ := h.slope
  refine ⟨n, K + C, visits_of_inverse hn hg ?_, ?_⟩
  · filter_upwards [step] with i hi
    refine le_antisymm (csSup_le' fun j hj => le_of_not_gt fun h => ?_)
      (le_csSup (bd _) (le_refl (g i)))
    have h₁ := mul_pos hc (sub_pos.mpr (Nat.cast_lt.mpr h))
    exact (add_lt_add_left (sub_pos.mp (h₁.trans_le (hi j h.le).1)) C).not_ge hj
  filter_upwards [hn.eventually step, eventually_ge_atTop (g 0)] with d hd h₀
  refine ⟨le_sub_iff_add_le'.mpr (Nat.sSup_mem ⟨0, h₀⟩ (bd d)), ?_⟩
  have gap : d ≤ g (n d + 1) := le_of_not_gt fun h =>
    (Nat.lt_succ_self _).not_ge (le_csSup (bd d) h.le)
  have bound := (hd _ (Nat.le_succ _)).2
  rw [Nat.cast_succ, add_sub_cancel_left, mul_one] at bound
  exact (sub_le_sub_right gap _).trans (by
    unfold g
    rw [add_sub_right_comm]
    exact add_le_add_left bound _)

public lemma PeakScale.grid (h : PeakScale a B peak) (_step : PositiveSteps B) :
    ∃ n, Grid a B peak id n := h

/-! ### Paired readings -/

@[expose] public def span (f : ℝ → ℝ) (Y : ℝ) := log (1 / f Y)

public lemma one_little {α : Type} {l : Filter α} {g : α → ℝ} (h : Tendsto g l atTop) :
    (fun _ => (1 : ℝ)) =o[l] g :=
  isLittleO_const_left.mpr (.inr (tendsto_atTop_mono (fun t => le_abs_self (g t)) h))

private lemma equivalent (h : (fun t => x t - z t) =O[atTop] (fun _ => (1 : ℝ)))
    (hz : Tendsto z atTop atTop) : x ~[atTop] z :=
  h.trans_isLittleO (one_little hz)

private lemma slack_error {p Δ : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ y in atTop, Accurate C (Δ y) (p y)) :
    (fun y => log (1 / Δ y) - p y) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine (isBigO_one_iff ℝ).mpr ⟨C, h.mono fun y hy => ?_⟩
  change ‖log (1 / Δ y) - p y‖ ≤ C
  rw [one_div, log_inv, ← neg_add', norm_neg]
  exact hy.2

public lemma MarkScale.law (h : MarkScale γ f) (p : 0 < γ) :
    Tendsto (exponent f) atTop (𝓝 γ) := by
  obtain ⟨_, h⟩ := h
  have e := equivalent (slack_error h) (mark_rising p).top
  refine (IsEquivalent.div (.refl (u := log)) e.symm).tendsto_nhds ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with y hy
  exact (div_div_cancel₀ hy.ne').symm

public lemma log_grid (p : 0 < a)
    (e : (fun y => z y - B ⌊log y / a⌋₊) =O[atTop] (fun _ => (1 : ℝ))) :
    ∃ n, Grid a B log z n := by
  let n y := ⌊log y / a⌋₊
  have hf := tendsto_log_atTop.atTop_div_const p
  refine ⟨n, ?_, (isBigO_one_iff ℝ).mpr ⟨a, ?_⟩, e⟩
  · exact visits_of_inverse (tendsto_nat_floor_atTop.comp hf)
      (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop p))
      (by filter_upwards with i; simp [n, p.ne'])
  · exact (tendsto_log_atTop.eventually (eventually_ge_atTop 0)).mono fun _ hy => floor_error p hy

public lemma ClockScale.grid (h : ClockScale a B f) (p : 0 < a) :
    ∃ n, Grid a B log (span f) n := by
  obtain ⟨_, h⟩ := h
  exact log_grid p (slack_error h)

public lemma Grid.spot {n} (g : Grid a B x z n) :
    ∃ C, ∀ᶠ t in atTop, Spot (fun m => a * m) B C (x t) (z t) := by
  obtain ⟨A, hA⟩ := (isBigO_one_iff ℝ).mp g.first
  obtain ⟨D, hD⟩ := (isBigO_one_iff ℝ).mp g.second
  exact ⟨max A D, ((eventually_map.mp hA).and (eventually_map.mp hD)).mono
    fun t h => ⟨n t, le_max_of_le_left h.1, le_max_of_le_right h.2⟩⟩

/-! ### Limits and cluster sets via the grid -/

@[expose] public def avg (B : ℕ → ℝ) (n : ℕ) := B n / n
@[expose] public def slopeRatio (a : ℝ) (B : ℕ → ℝ) (n : ℕ) := a / avg B n

public lemma PositiveSteps.avg_bounds (s : PositiveSteps B) :
    ∃ c > (0 : ℝ), ∃ C, ∀ᶠ n in atTop, avg B n ∈ Set.Icc c C := by
  obtain ⟨c, hc, C, h⟩ := s.bounds
  refine ⟨c, hc, C, ?_⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn hpos
  exact ⟨(le_div_iff₀ hpos).mpr hn.1, (div_le_iff₀ hpos).mpr hn.2⟩

private lemma cluster_iff (e : x ~[atTop] z) (l : ℝ) :
    MapClusterPt l atTop x ↔ MapClusterPt l atTop z := by
  rw [mapClusterPt_iff_ultrafilter, mapClusterPt_iff_ultrafilter]
  exact exists_congr fun _ => and_congr_right fun hu => (e.mono hu).tendsto_nhds_iff

-- Both observed exponents have these properties by asymptotic equivalence.

public structure Ratios (a : ℝ) (B : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  limits (l : ℝ) : Tendsto f atTop (𝓝 l) ↔ Tendsto (slopeRatio a B) atTop (𝓝 l)
  cluster (l : ℝ) : MapClusterPt l atTop f ↔ MapClusterPt l atTop (slopeRatio a B)
  bounds : InBounds f

variable {n : ℝ → ℕ}

public lemma Grid.ratios (g : Grid a B x z n) (s : PositiveSteps B) (p : 0 < a) :
    Ratios a B (x / z) := by
  have hn : Tendsto n atTop atTop := g.visits.le
  have e : (x / z) ~[atTop] (slopeRatio a B ∘ n) := by
    have u := equivalent g.first ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop p)
    have v := equivalent g.second (s.tendsto.comp hn)
    exact (u.div v).congr_right (Eventually.of_forall fun _ => (div_div_eq_mul_div ..).symm)
  constructor
  · intro l
    rw [e.tendsto_nhds_iff, ← tendsto_map'_iff, g.visits]
  · intro l
    rw [cluster_iff e, mapClusterPt_comp, g.visits]
  · obtain ⟨φ, hφ, eqn⟩ := e.exists_eq_mul
    obtain ⟨c, hc, C, h⟩ := s.avg_bounds
    obtain ⟨_, h₁, h₂⟩ := h.exists
    have lp := div_pos p ((hc.trans_le h₁).trans_le h₂)
    refine ⟨_, mul_pos (half_pos zero_lt_one) lp, 2*(a/c), ?_⟩
    filter_upwards [hn.eventually h,
      hφ.eventually (Icc_mem_nhds (half_lt_self zero_lt_one) one_lt_two), eqn]
      with t h k eq
    have cp := hc.trans_le h.1
    rw [eq]
    exact ⟨mul_le_mul k.1 (div_le_div_of_nonneg_left p.le cp h.2) lp.le
        ((half_pos zero_lt_one).le.trans k.1),
      mul_le_mul k.2 (div_le_div_of_nonneg_left p.le hc h.1)
        (div_pos p cp).le zero_le_two⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
