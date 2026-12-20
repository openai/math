module

public import OAI.NumberTheory.BSD.C10.Shadow.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination

/-!
# Approximating prefix distance via shadow

* `sh_error` is a finite loss estimate uniform in target.
* `sh_approx_between` lets us read distance to a strict prefix in a
  subinterval through ambient pressure. Uses endpoint penalties; these can
  alternatively be imposed on sufficiently close targets, e.g., templates.

Here pressure properties and derivative are explicit hypotheses
(discharge elsewhere).
-/

set_option autoImplicit false
public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR Set Filter
open scoped Topology

variable {L : Type*} [RankLat L] {D : Degree L} {W : ℝ → Penalty L → ℝ}
    (lower : ∀ t p x, D.reg x → D.d x + t * len x - p.cost x ≤ W t p)
    (upper : ∀ t p c, (∀ x, D.reg x → D.d x + t * len x - p.cost x ≤ c) → W t p ≤ c)
/-- `W` permits reading distance to a prefix `P` in `[a,b]` at threshold `s`. -/
structure ReadsDistance (W : ℝ → Penalty L → ℝ) (a b : L) (s : ℝ) (P : L) : Prop where
  lo : a ≤ P
  hi : P ≤ b
  approx {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop, ∀ᶠ z in 𝓝 (a,b), ∀ C,
      |sh W len (-s + R) l (Penalty.one R z.1 + Penalty.one R z.2) C - l * dist P C|
        ≤ ε * l

include lower upper

/-- If `P` is a regular candidate cut near attaining pressure at `(t,p)`,
the shadow approximates `l * dist P ·`, uniformly. -/
theorem sh_error {P : L} (hP : D.reg P)
    (t : ℝ) {l : ℝ} (hl : 0 ≤ l) (p : Penalty L) (C : L) :
    |sh W len t l p C - l * dist P C| ≤
      W t p + W (t-l) p - 2 * (D.d P + t * len P - p.cost P) + l * len P := by
  rw [sh, dist_eq_d1, d1_eq, abs_sub_le_iff]
  constructor
  · -- Test P in the additional-penalty pressure.
    have h := lower t (Penalty.one l C + p) P hP
    rw [Penalty.add_cost, Penalty.one_cost, max_eq_left hl] at h
    linear_combination 2 * h + l * gap_sub_rev P C
  · -- Sort with P.
    have h : W t (Penalty.one l C + p) ≤
        W t p + W (t-l) p - (D.d P + t * len P - p.cost P)
        + l * len P - l * gap P C := by
      refine upper _ _ _ fun Y hY => ?_
      rw [Penalty.add_cost, Penalty.one_cost, max_eq_left hl]
      linear_combination
        lower t p _ (D.reg_sup hP hY) +
        lower (t-l) p _ (D.reg_inf hP hY) +
        D.supermod hP hY - t * len_val P Y + p.cost_submod P Y +
        l * gap_triangle P Y C + l * gap_eq P Y
    linear_combination 2 * h - l * gap_sub_rev P C

/-- With endpoint penalty targets `(x,y)` sufficiently close to `(a,b)`,
shadow reads distance to a prefix in `[a,b]`. The quantifiers are nested. -/
theorem sh_approx_between {a b P : L} {s : ℝ} (hP : D.OptBetween a b s P)
    (hderiv : HasDerivWithinAt (D.callBetween a b) (-(len P - len a)) (Ioi s) s)
    (hend : ∀ t, Tendsto (fun R =>
        W (t + R) (Penalty.one R a + Penalty.one R b) - R * len a)
      atTop (𝓝 (D.d a + t * len a + D.callBetween a b (-t))))
    (hc : ∀ R, 0 ≤ R → ∀ t, Continuous (fun z : L × L =>
      W t (Penalty.one R z.1 + Penalty.one R z.2))) :
    ReadsDistance W a b s P := by
  refine ⟨hP.lo, hP.hi, fun {ε} he => ?_⟩
  have hl : Tendsto (fun l => s + l) (𝓝[>] (0 : ℝ)) (𝓝[>] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 (0 : ℝ))).const_add s))
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact lt_add_of_pos_right s hl
  have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv).comp hl
  filter_upwards [hslope.eventually
      (gt_mem_nhds <| lt_add_of_pos_right _ he), self_mem_nhdsWithin] with l hs hlpos
  change 0 < l at hlpos
  change slope _ _ (s+l) < _ at hs
  rw [slope_def_field, add_sub_cancel_left, div_lt_iff₀ hlpos] at hs
  let target := ε * l + 2 * (D.d P + -s * len P) - l * len P
  have htarget :
      (D.d a + -s * len a + D.callBetween a b (- -s))
        + (D.d a + -(s+l) * len a + D.callBetween a b (- -(s+l))) < target := by
    rw [neg_neg, neg_neg]
    unfold target
    linear_combination hs - 2 * hP.eqBetween
  filter_upwards [((hend (-s)).add (hend (-(s+l)))).eventually (gt_mem_nhds htarget),
    eventually_ge_atTop (0 : ℝ)] with R hR hRpos
  let p (z : L × L) := Penalty.one R z.1 + Penalty.one R z.2
  let err (z : L × L) :=
    W (-s+R) (p z) + W (-s+R-l) (p z)
    - 2 * (D.d P + (-s+R) * len P - (p z).cost P) + l * len P
  have he0 : err (a,b) < ε * l := by
    change _ + _ < _ at hR
    simp only [err, p, Penalty.add_cost, Penalty.one_cost, max_eq_left hRpos,
      gap_of_ge hP.lo, gap_of_le hP.hi, show -s + R - l = -(s+l)+R by ring]
    unfold target at hR
    linear_combination hR
  have hcc : Continuous (fun z => (p z).cost P) := by
    simp only [p, Penalty.add_cost, Penalty.one_cost]
    fun_prop
  have hec : Continuous err :=
    (((hc R hRpos _).add (hc R hRpos _)).sub
      (continuous_const.mul (continuous_const.sub hcc))).add continuous_const
  filter_upwards [(hec.tendsto (a,b)).eventually (gt_mem_nhds he0)] with z hz
  intro C
  exact (sh_error lower upper hP.reg _ hlpos.le (p z) C).trans (le_of_lt hz)

end OAI.NumberTheory.BSD.C10
