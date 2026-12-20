module
public import OAI.NumberTheory.BSD.C10.Shadow.Compare
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
public import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Shadows read distance to strict prefixes

Completes the bridge to strict prefix distance for the closed degree API.
Also: any near optimizer with endpoint penalties is close to the strict
prefix if we move a little into lower width territory. In particular to
contain the prefix in a closed set it suffices to have near optimizers there.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10
open HeckeWeil.AR Set Filter Topology Penalty
variable {L : Type*} [RankLat L] {D : Degree L} {a b : L}

private lemma cont_pair {W : ℝ → Penalty L → ℝ} (h : PressureAx len W)
    {r} (hr : 0 ≤ r) (t) :
    Continuous (fun z : L × L => W t (one r z.1 + one r z.2)) := by
  let f (z : L × L) := W t (one r z.1 + one r z.2)
  have hf (z y : L × L) : f z - f y ≤ r * gap z.1 y.1 + r * gap z.2 y.2 := by
    rw [← sub_add_sub_cancel _ (W t (one r y.1 + one r z.2)) _]
    apply add_le_add (h.move t hr ..)
    simp only [f]
    rw [h.comm, h.comm _ (one r y.1)]
    exact h.move t hr ..
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have havo : Continuous fun y : L × L => f z + (r * gap y.1 z.1 + r * gap y.2 z.2) := by fun_prop
  have hbvo : Continuous fun y : L × L => f z - (r * gap z.1 y.1 + r * gap z.2 y.2) := by fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ _
    (fun y => sub_le_comm.mp (hf z y)) (fun y => sub_le_iff_le_add'.mp (hf y z))
  · simpa using hbvo.tendsto z
  · simpa using havo.tendsto z

theorem readsDistance_strictBetween (h : D.Closed)
    (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) (s : ℝ) :
    ReadsDistance D.pressure a b s (D.strictBetween a b s) :=
  sh_approx_between
    (fun _ _ _ hx => D.le_pressure hx ..)
    (fun _ _ _ hx => D.pressure_le hx)
    (h.opt_strictBetween ha hab s)
    (h.hasDerivWithinAt_callBetween_right ha hab s)
    (D.tendsto_pressure_pair ha hab hb (h.regularUSC _ ha) (h.regularUSC _ hb))
    (fun _ hr => cont_pair D.pressureAx hr)

/-- At a midpoint width optimizer, shadow is dominated by second difference
in width (itself expressible by shadows against the top cut). -/
theorem sh_midpoint {x : L} (hx : D.reg x)
    (t : ℝ) {l : ℝ} (hl : 0 ≤ l) (p : Penalty L) :
    sh D.pressure len t l p x ≤
      sh D.pressure len t l p ⊤ - 2 * sh D.pressure len t (l/2) p ⊤ +
      2 * (D.pressure (t-l/2) p - (D.d x + (t-l/2) * len x - p.cost x)) := by
  simp only [sh]
  rw [D.pressureAx.top t hl, D.pressureAx.top t (by positivity : 0 ≤ l/2)]
  have h := D.le_pressure hx t (one l x + p)
  rw [add_cost, one_cost, gap_self, mul_zero, zero_add] at h
  linear_combination 2 * h

theorem ReadsDistance.near_midpoint {P : L} {s : ℝ}
    (h : ReadsDistance D.pressure a b s P) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop, ∀ᶠ z in 𝓝 (a,b),
      let t := -s + R - l/2
      let p := one R z.1 + one R z.2
      ∀ x, D.reg x →
        D.pressure t p < D.d x + t * len x - p.cost x + ε/5 * l →
        dist P x < ε := by
  have hhalf : Tendsto (fun l => l/2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 (0 : ℝ))).div_const 2))
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact half_pos (show 0 < l from hl)
  have ha := h.approx (by positivity : 0 < ε/5)
  filter_upwards [ha, hhalf.eventually ha, self_mem_nhdsWithin] with l hl hl' hlpos
  change 0 < l at hlpos
  filter_upwards [hl, hl'] with R hR hR'
  filter_upwards [hR, hR'] with z hz hz'
  dsimp only
  intro x hx hx'
  apply (mul_lt_mul_iff_right₀ hlpos).mp
  linear_combination
    sh_midpoint hx (-s+R) hlpos.le (one R z.1 + one R z.2) +
    (abs_sub_le_iff.mp (hz x)).2 + (abs_sub_le_iff.mp (hz ⊤)).1 +
    2 * (abs_sub_le_iff.mp (hz' ⊤)).2 + 2 * hx'

/-- If maximizers at every positive width with endpoint penalties can be
taken in a distinguished class, the strict prefix lies in its closure. -/
theorem strictBetween_mem_closure {T : Set L} (h : D.Closed)
    (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hm : ∀ (t R : ℝ), 0 < t → 0 < R →
      let p := one R a + one R b
      ∃ x ∈ T, D.reg x ∧ D.d x + t * len x - p.cost x = D.pressure t p)
    (s : ℝ) :
    D.strictBetween a b s ∈ closure T := by
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  have hn := (readsDistance_strictBetween h ha hab hb s).near_midpoint he
  obtain ⟨l,hln,hl⟩ := (hn.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  change 0 < l at hl
  obtain ⟨R,hRn,hR,ht⟩ :=
    (hln.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (s+l/2)))).exists
  obtain ⟨x,hxT,hx,hxe⟩ := hm (-s+R-l/2) R (by linarith only [ht]) hR
  exact ⟨x,hxT,hRn.self_of_nhds x hx (hxe.ge.trans_lt (lt_add_of_pos_right _ (by positivity)))⟩

end OAI.NumberTheory.BSD.C10
