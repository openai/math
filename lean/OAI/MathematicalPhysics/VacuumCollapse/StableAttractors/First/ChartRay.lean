module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Round
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFreq

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.RoundAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartRay.Stage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Ray estimate transfer

Here we bridge two ways of stating the null-ray estimates of
V C1.1, C2.1. Cylinders (V B1): between time slices; exponential
bounds for frequency ratios and differential. Punctured space
(cf. C8.1): one chart, bounds measured against radial growth.
There "outgoing" steps go away from `x⁰=0` (can go either
way if starting at zero), and our gentleness uses *full phase*
tangents and a specific clock (`dx⁰ / radius`).

* `damps_of_freq`: take cylinder frequency bounds to damping
  (e.g., to feed smoothing, V C4/D14).
* `gentle_of_round`: prove gentleness for round models
  (inputs for cycling). Stability etc. can then be applied in
  punctured coordinates (`Reduction.Scales`).

## Proof guide

Start with a metric in punctured space and its image on the
cylinders (`toPair`), at a common period. Treat the sides
separately (a `Stage`); then each outgoing step can be treated
on one side. Below the **frequency** in either chart uses
the magnitude of the spatial momentum in the chart itself,
additionally multiplied in punctured space by Euclidean radius
(to normalize for dilation).

* `ChartPhase`: phase-space lift of the chart preserves ray field
  up to change of speed. Invariant comparisons by compactness:
  e.g., frequencies comparable, and log radius equals ± cylinder
  time up to bounded error. `picture`: use direction and log
  frequency for the tangent norm on the cylinder.
* time change (integrate relative clock; differentiate
  to relate differentials). Transfer results by realizing outgoing
  segments in a single cylinder (past in inner, future in outer),
  so log radius growth agrees with absolute cylinder duration up
  to bounded error: exponential rates on all cylinder segments
  become exponents for powers of radial growth (use positive rates
  for the differential).
* Here: supply the cylinder rates. Frequency part is immediate
  from `Cyl.Freq`, also obtained in the round case by the generator
  criterion. In that case we bound the differential too. The
  ingredient `diff_growth` from the attractor theory already
  gives joint direction and log-frequency estimates; `picture`
  then lets us treat arbitrary phase tangents. On each side this
  works at any rate greater than the generator rate magnitude.
  We allow ample slack in the final statement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Cyl

-- begin internal

noncomputable section

namespace ChartRay.Stage
open Extensions

open Ray Real Set
open scoped Accelerate FastAdditive

variable (A : Stage) {r : ℝ} {p : Passage.Profile} {z : Port} {t : ℝ}

/-! ### Frequency growth -/

theorem rev_factor (h : A.Clip t z) :
    A.factor (-t) (A.run t z) = (A.factor t z)⁻¹ := by
  change freq (A.run (-t) (A.run t z)).2 / freq (A.run t z).2 =
    (freq (A.run t z).2 / freq z.2)⁻¹
  rw [A.run_rev h, inv_div]

theorem gain_freq (f : Freq A.G (tube 1) (-r) r) : A.Gain r := by
  obtain ⟨B, h⟩ := f.bound
  have b {t z} (k : A.Clip t z) (u : 0 ≤ t) :
      -r * t - B ≤ log (A.factor t z) ∧ log (A.factor t z) ≤ r * t + B := by
    have h := h _ _ _ (le_add_of_nonneg_right u) k
    rw [add_sub_cancel_left] at h
    exact h
  refine ⟨max 1 (exp B), le_max_left .., fun {t z} k => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)
  have pos : 0 < A.factor t z := k.flows.factor_pos
  rw [← exp_add, ← log_le_iff_le_exp pos]
  rcases le_total 0 t with u | u
  · rw [abs_of_nonneg u, add_comm]
    exact (b k u).2
  have lo := (b k.reverse (neg_nonneg.mpr u)).1
  rw [A.rev_factor k, log_inv, neg_mul, ← neg_add', neg_le_neg_iff] at lo
  rwa [abs_of_nonpos u, add_comm]

-- On generators we have the exact rate; the attractor theory then
-- controls all clips with an arbitrarily small rate loss.

theorem round_freq (h : Passage.Round p (toPair A.g))
    (hr : p.rate A.s < r) : Freq A.G (tube 1) (-r) r := by
  have a := h.attractor A.s 0
  obtain ⟨L, pos, hp, hq⟩ := a.period
  refine Freq.of_generators ⟨pos, a.good, a.horizon, hp, hq⟩ a.attracts ?_
  intro t θ hθ
  obtain ⟨D, hd⟩ := exists_gt (max 1 (1 / (r - p.rate A.s)))
  obtain ⟨d, q⟩ := max_lt_iff.mp hd
  refine ⟨t + D, add_le_add le_rfl d.le, ?_⟩
  have n : θ ≠ 0 := len_pos.mp ((show len θ = 1 from hθ).symm ▸ zero_lt_one)
  unfold G
  rw [h.factor A.s t (t + D) n, log_exp, add_sub_cancel_left]
  rw [neg_mul, show -(r * D) + 1 = -(r * D - 1) by ring, mem_Ioo, ← abs_lt,
    mul_assoc, abs_mul, A.s.sign_abs, one_mul,
    abs_of_pos (mul_pos (h.rate_pos _) (zero_lt_one.trans d)),
    lt_sub_comm, ← sub_mul]
  exact (div_lt_iff₀' (sub_pos.mpr hr)).mp q

/-! ### Differential growth -/

-- Arguments: start time, end time, initial phase.

def dirEnd (q : ℝ × Port) := dflow A.G q.1 q.2.1 q.2.2

def logAmp (q : ℝ × Port) := log (Ray.factor A.G q.1 q.2.1 q.2.2)

-- In normalized variables, use just direction and log-factor (at
-- normalized frequency!) to compute the full phase evolution.

theorem update (h : A.Path A.region t z) :
    let y := picture z
    let q := times t y.2
    picture (A.run t z) = (A.logAmp q + y.1, q.2.1, A.dirEnd q) := by
  dsimp only [picture, run, logAmp, times, dirEnd]
  rw [h.flows.factor_dir, h.flows.dflow_dir,
    h.flows.freq_flow, log_mul h.flows.factor_pos.ne' h.flows.freq_start.ne']
  rfl

theorem picture_clip (h : A.Clip t z) : A.Clip t (picture z).2 :=
  Segment.to_dir h

-- Differentiate `update` on a clip, along a line in initial data.
-- Thus w is the variation of q (variation of both times together,
-- since the duration t is fixed).

theorem tangent (h : A.Clip t z) (v : Port) :
    let q := times t (picture z).2
    let b := fderiv ℝ picture z v
    let w := times 0 b.2
    fderiv ℝ picture (A.run t z) (fderiv ℝ (A.run t) z v) =
      (fderiv ℝ A.logAmp q w + b.1, w.2.1, fderiv ℝ A.dirEnd q w) := by
  intro q b w
  have lhs := (picture_reg h.end_band.2).diff1.along_path ((A.run_diff h).along_line v) (by simp)
  have d := (picture_reg h.start_band.2).diff1.along_line v
  let p (s : ℝ) := times t (picture (z + s • v)).2
  have dp : HasDerivAt p w 0 := by
    rw [show w = (b.2.1, b.2.1, b.2.2) by simp [w, times]]
    have dt := d.snd_val.fst_val
    exact dt.prodMk ((dt.add_const _).prodMk d.snd_val.snd_val)
  have p0 : p 0 = q := by simp [p, q]
  have f := (A.picture_clip h).flows
  have cl : CAt 1 A.logAmp q := f.factor_reg.log f.factor_pos.ne'
  have cd : CAt 1 A.dirEnd q := f.dreg
  have logPart := (cl.diff1.along_path dp p0).add d.fst_val
  have other := dp.snd_val.fst_val.prodMk (cd.diff1.along_path dp p0)
  have rhs := logPart.prodMk other
  exact lhs.unique (rhs.congr_of_eventuallyEq ((h.wider.nearby v).mono fun _ hw => A.update hw))

-- Auxiliary growth cost at normalized phase.

def bill (q : ℝ × Port) :=
  ‖fderiv ℝ A.dirEnd q‖ + ‖fderiv ℝ A.logAmp q‖

theorem charge (h : A.Clip t z) (v : Port) :
    breadth (A.run t z) (fderiv ℝ (A.run t) z v) ≤
      (A.bill (times t (picture z).2) + 1) * breadth z v := by
  let q := times t (picture z).2
  let b := fderiv ℝ picture z v
  let w := times 0 b.2
  have hw : ‖w‖ ≤ ‖b‖ := by
    rw [show ‖w‖ = ‖b.2‖ by simp [w, times, Prod.norm_def]]
    exact norm_snd_le _
  have a : ‖fderiv ℝ A.logAmp q‖ ≤ A.bill q := le_add_of_nonneg_left (norm_nonneg _)
  have d : ‖fderiv ℝ A.dirEnd q‖ ≤ A.bill q := le_add_of_nonneg_right (norm_nonneg _)
  have m := (norm_nonneg _).trans a
  rw [breadth, A.tangent h, add_mul, one_mul]
  refine max_le ((norm_add_le ..).trans (add_le_add ?_ (norm_fst_le b))) (max_le ?_ ?_)
  · exact ContinuousLinearMap.le_of_opNorm_le_of_le _ a hw
  · exact ((norm_fst_le w.2).trans ((norm_snd_le w).trans hw)).trans
      (le_add_of_nonneg_left (mul_nonneg m (norm_nonneg _)))
  · exact (ContinuousLinearMap.le_of_opNorm_le_of_le _ d hw).trans
      (le_add_of_nonneg_right (norm_nonneg _))

-- Use diff_growth at arbitrarily small rate (here r - r').
-- Even on reversed clips we still get our rate r.

theorem bill_rate (h : Passage.Round p (toPair A.g))
    (hr : p.rate A.s < r) :
    ∃ M > (0 : ℝ), ∀ {t z}, A.Clip t z → freq z.2 = 1 →
      A.bill (times t z) ≤ M * exp (r * |t|) := by
  obtain ⟨r', hr', lt⟩ := exists_between hr
  have hd := sub_pos.mpr lt
  obtain ⟨B, hB, b⟩ := A.gain_freq (A.round_freq h hr')
  obtain ⟨C, hC, c⟩ := (h.attractor A.s 0).diff_growth (h.growth A.s hd) hd zero_lt_one
  refine ⟨C * B, by positivity, fun {t z} k hz => ?_⟩
  have g := c z.1 (z.1 + t) z.2 (by rw [hz]; norm_num) k
  rw [add_sub_cancel_left] at g
  let weight := if 0 ≤ A.s.sign * t then 1 else (A.factor t z)⁻¹
  -- Pay for the extra weight at the frequency rate.
  have hw : weight ≤ B * exp (r' * |t|) := by
    unfold weight
    split
    · have pos := (h.rate_pos _).trans hr'
      exact one_le_mul_of_one_le_of_one_le hB (one_le_exp (mul_nonneg pos.le (abs_nonneg _)))
    · have d := b k.reverse
      rw [A.rev_factor k, abs_neg] at d
      exact d
  calc
    _ ≤ C * exp ((r - r') * |t|) * weight := by
      refine le_trans ?_ g
      rw [bill]
      exact add_le_add (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))) le_rfl
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hw (mul_nonneg hC.le (exp_pos _).le)).trans_eq ?_
      rw [mul_mul_mul_comm, ← exp_add, sub_mul, sub_add_cancel]

theorem stretch (h : Passage.Round p (toPair A.g))
    (hr : p.rate A.s < r) : A.Stretch r := by
  obtain ⟨M, hM, m⟩ := A.bill_rate h hr
  have hp := (h.rate_pos _).trans hr
  refine ⟨M + 1, by positivity, fun {t z} k v => ?_⟩
  refine (A.charge k v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [add_mul, one_mul]
  exact add_le_add (m (A.picture_clip k) (freq_dir k.start_band.2)) (one_le_exp (by positivity))

end ChartRay.Stage
end

/-! ### Conclusion: signs dictate cylinder -/

open Red ChartRay Filter

private theorem side_for {z : RayPt} (hz : z ∈ rays)
    {t : ℝ} (ht : 0 ≤ t * z.1 0) :
    ∃ s : Side, z.1 ∈ pun s '' tube 1 ∧ 0 ≤ s.sign * t := by
  rcases mul_nonneg_iff.mp ht with ⟨h, k⟩ | ⟨h, k⟩
  · exact ⟨.outer, pun_range_outer hz.1 k, mul_nonneg zero_le_one h⟩
  · exact ⟨.inner, pun_range_inner hz.1 k,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr zero_le_one) h⟩

private theorem both_sides {P : Side → ℝ → Prop}
    (h : ∀ s, ∀ᶠ K in atTop, P s K) :
    ∀ᶠ K in atTop, ∀ s, P s K := by
  filter_upwards [h .inner, h .outer] with K hi ho s
  cases s
  · exact hi
  · exact ho

-- end internal

/-- Damping for a sufficiently low frequency growth rate. -/
public theorem damps_of_freq {g : GField} (h : Good 10 (toPair g))
    {L : ℝ} (hL : 0 < L) (hp : ∀ s, Periodic (toPair g s) L)
    {n : ℕ} {r : ℝ} (hr : 0 < r) (hn : r < 1 / (n + 1 : ℝ))
    (hf : ∀ s, Freq (toPair g s) (tube 1) (-r) r) :
    Solve.Damps n g := /-impl-/ by
  let A (s : Side) : Stage := ⟨g, s, L, hL, h.of_le (by decide), hp⟩
  obtain ⟨K, k⟩ := (both_sides (fun s =>
    (A s).pays_frequency hr.le ((A s).gain_freq (hf s)))).exists
  refine ⟨r, ⟨hr.le, hn⟩, K, fun z hz t ht => ?_⟩
  obtain ⟨s, e, sign⟩ := side_for hz ht
  exact (k s z hz e t sign 0).1

/-- Round models with sufficiently low rates are gentle. -/
public theorem gentle_of_round {a : Passage.Profile} {g : GField}
    (h : Passage.Round a (toPair g)) {ν : ℝ}
    (hlt : ∀ s, 10 * a.rate s < ν) :
    Red.Gentle g ν := /-impl-/ by
  let A (s : Side) : Stage :=
    ⟨g, s, 1, zero_lt_one, h.good.of_le (by decide), fun u => h.periodic u 1⟩
  let r := ν / 2
  have small (s : Side) : a.rate (A s).s < r := by
    unfold r
    linarith only [hlt (A s).s, h.rate_pos (A s).s]
  have hr : 0 < r := (h.rate_pos _).trans (small .inner)
  -- Get both estimates uniformly.
  have f := both_sides fun s =>
    (A s).pays_frequency hr.le ((A s).gain_freq ((A s).round_freq h (small s)))
  have w := both_sides fun s => (A s).pays_width hr ((A s).stretch h (small s))
  refine Filter.Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / r), f, w] with K k k' f w
  refine ⟨k, r, ⟨hr.le, ?_⟩, fun z hz t ht => ?_⟩
  · rw [le_sub_comm, show ν - r = r by unfold r; ring]
    exact (one_div_le (zero_lt_one.trans_le k) hr).mpr k'
  obtain ⟨s, e, sign⟩ := side_for hz ht
  exact ⟨(f s z hz e t sign 0).1, (f s z hz e t sign 0).2, w s z hz e t sign⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
