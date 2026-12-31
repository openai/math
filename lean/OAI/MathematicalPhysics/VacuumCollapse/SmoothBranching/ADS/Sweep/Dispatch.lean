module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Current
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Sweeping a compact with a current

Argument for uniqueness of the reflecting evolution and for constraint
discharge. Here we abstract from the systems: the hypothesis is an
energy identity or inequality in divergence form (for a causal current,
with zero flux on the wall).

* `grow`: construction of slightly larger drained compacts, with
  robustness to variation of metric.
* `density_zero`: exact discharge. Also nonstandard wrappers
  (`transfer`, `density_pointwise`).
* `density_small`: approximate discharge with polynomial loss, interior
  case. Uses some of the same arguments as `density_zero`, replacing
  a zero-data boundary condition by a bottom growth estimate.

Trace mechanism as in PDE.Propagate.Proofs for waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Dispatch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Cone.Extensions SmoothBranching.Extensions
open Metric

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma jet_lip {s : Set X} (hs : Convex ℝ s) {a : X} {f : Hy (X → Y)}
    (hf : ∀ z : Hy X, Near (𝓝[s] a) z → JetAt .base 1 1 f z)
    {x y : Hy X} (hx : Near (𝓝[s] a) x) (hy : Near (𝓝[s] a) y) :
    ∃ C : ℝ, 0 < C ∧ Ev (dist (f x) (f y) ≤ C * dist x y) := by
  obtain ⟨C, hc, hb⟩ := stencil_const (jnorm 1 f) (fun _ => 1)
    (fun z hz => Budget.bound_base.mp (hf z hz).bound)
  have hd := stencil_ev (fun z => ContDiffAt ℝ 1 f z) fun z hz => by
    simpa using (hf z hz).cd
  obtain ⟨U, hu, he⟩ := (stencil_unbox
    (fun z => DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ C)).mp <|
    (hd.and hb).mono fun z hz => by
      filter_upwards [hz.1, hz.2] with i hdi hbi
      rw [abs_one, mul_one] at hbi
      exact ⟨hdi.differentiableAt one_ne_zero,
        (fderiv_le_jnorm le_rfl).trans ((le_abs_self _).trans hbi)⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp hu
  have hm := inter_mem_nhdsWithin s (ball_mem_nhds a hr)
  refine ⟨C, hc, ?_⟩
  filter_upwards [he, hx.mem hm, hy.mem hm] with i hi hxi hyi
  rw [dist_eq_norm, dist_eq_norm]
  exact ((convex_ball _ _).inter hs).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z (hr' hz)).1) (fun z hz => (hi z (hr' hz)).2) ⟨hyi.2, hyi.1⟩ ⟨hxi.2, hxi.1⟩
end

variable {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
    {h : Hy (V 4 → Mat 4 4)} {p : V 4}

/-! ## Continuity of cones -/

def up : V 4 := tx 1 0
lemma up_norm : ‖up‖ = 1 := by rw [up, tx_single_zero, Pi.norm_single, norm_one]

lemma cone_cont (hg : Plumb d g K) (hp : p ∈ K) (hs : p ∈ d.tube) :
    ContinuousWithinAt g.cone d.tube p ∧ (g.cone p).Good ∧ (g.cone p).time up := by
  have he := hg p hp
  obtain ⟨hu, heq, hc⟩ := he.self_of_nhdsWithin hs
  unfold ContinuousWithinAt
  rw [heq]
  refine ⟨?_, hu.sliced.good, hu.time⟩
  exact (hc.tendsto.cone_ofSlice hu.sliced (he.mono fun _ h => h.1.sliced.isSymm)).congr'
    (he.mono fun _ h => h.2.1.symm)

lemma tracks_limit (ht : Tracks d g K h) (hp : p ∈ K) (hs : p ∈ d.tube) :
    ∃ m : Mat 4 4, Upright m ∧ (∀ v, (Cone.ofSlice m).causal v → g.causal p v) ∧
      ∀ x : Hy (V 4), Near (𝓝[d.tube] p) x →
        Near (𝓝 m) (h x) ∧ Ev (Upright (h x)) ∧
        Near (𝓝 (Cone.ofSlice m)) (Cone.ofSlice (h x)) := by
  obtain ⟨m, hm, hu, hs'⟩ := ht.limit p hp
  refine ⟨m, hu, hs', fun x hx => ?_⟩
  obtain ⟨C, _, hb⟩ := jet_lip d.convex_tube (fun z hz => ht.bound z (.of_within hp hz))
    ((Near.const p).within (ev_const.mpr hs)) hx
  have hm' : Near (𝓝 m) (h x) := by
    refine hm.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) hb ?_)
    simpa using (Near.const C).mul ((Near.const p).dist hx.of_within) |>.tendsto
  have he := ht.symm x (.of_within hp hx)
  have hc := hm'.tendsto.cone_ofSlice hu.sliced he
  have he' := (hm'.tendsto.eventually_sliced hu.sliced he).and
    (hc.eventually_time_const hu.time)
  exact ⟨hm', he'.mono fun _ h => ⟨h.1, h.2⟩, hc⟩

/-! ## Cone distortion estimates

On a fixed neighborhood the moving metrics have uniformly bounded
speed and a Lipschitz-type bound on their cones (`hop`). On a smaller
neighborhood their cones plus an arbitrarily prescribed positive
vertical correction are inside the reference cones (`tip`). -/

def tilt (b : ℝ) (v : V 4) : V 4 :=
  v + (b * v 0) • up

lemma tilt_zero (b : ℝ) (v : V 4) :
    tilt b v 0 = (1 + b) * v 0 := by
  change v 0 + b * v 0 * 1 = _
  rw [add_mul, one_mul, mul_one]

lemma tilt_smul (a b : ℝ) (v : V 4) :
    tilt b (a • v) = a • tilt b v := by
  simp only [tilt, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  rw [mul_left_comm b]

lemma unit_ind {P : V 4 → Prop} {c : Cone 4}
    (P0 : P 0) (ps : ∀ r : ℝ, 0 < r → ∀ v, P v → P (r • v))
    (pu : ∀ v, ‖v‖ = 1 → c.causal v → P v) :
    ∀ v, c.causal v → P v := by
  intro v hv
  by_cases hz : v = 0
  · exact hz.symm ▸ P0
  have hp := norm_pos_iff.mpr hz
  rw [← smul_inv_smul₀ hp.ne' v]
  exact ps _ hp _ (pu _ (norm_smul_inv_norm (𝕜 := ℝ) hz) (hv.smul (inv_nonneg.mpr hp.le)))

lemma unit_near {v : Hy (V 4)} (hv : Ev (‖v‖ = 1)) :
    ∃ u : V 4, u ≠ 0 ∧ Near (𝓝 u) v := by
  obtain ⟨u, hu⟩ := exists_near_of_norm_le (hv.mono fun h => h.le)
  have he := hu.norm.eq_of_const hv
  exact ⟨u, norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero), hu⟩

def Leap (r b : ℝ) (c c' : Cone 4) : Prop :=
  ∀ v, c.causal v → r * ‖v‖ ≤ v 0 ∧ c'.causal (tilt b v)

lemma leap_unit {c c' : Cone 4} {r b : ℝ}
    (h : ∀ v, ‖v‖ = 1 → c.causal v → r ≤ v 0 ∧ c'.causal (tilt b v)) : Leap r b c c' := by
  apply unit_ind
  · simpa [tilt] using c'.causal_zero
  · rintro s hs v ⟨hv, ht⟩
    rw [tilt_smul, norm_smul, Real.norm_of_nonneg hs.le, mul_left_comm r]
    exact ⟨mul_le_mul_of_nonneg_left hv hs.le, ht.smul hs.le⟩
  · intro v hv hc
    rw [hv, mul_one]
    exact h v hv hc

lemma tilt_bound {m : Mat 4 4} (hm : Upright m) {v : V 4} {b r C : ℝ}
    (hb : 0 ≤ b) (hv : 0 ≤ v 0)
    (hv' : bil m v v ≤ C * (r * b))
    (hg : C * r ≤ -(2 * v 0 * bil m v up)) : (Cone.ofSlice m).causal (tilt b v) := by
  rw [hm.sliced.causal_iff, tilt_zero]
  refine ⟨?_, mul_nonneg (add_nonneg zero_le_one hb) hv⟩
  have ht : bil m up up < 0 := hm.sliced.good.neg hm.time
  rw [tilt, bil_add_self hm.sliced.isSymm, bil_smul_right, bil_smul_smul]
  refine add_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le)
  rw [← mul_assoc] at hv'
  have he : -(2 * v 0 * bil m v up) * b = -(2 * (b * v 0 * bil m v up)) := by ring
  rw [← le_sub_iff_add_le, zero_sub]
  exact hv'.trans ((mul_le_mul_of_nonneg_right hg hb).trans he.le)

lemma leap_hy (ht : Tracks d g K h) (hp : p ∈ K) (hs : p ∈ d.tube)
    {x y : Hy (V 4)} (hx : Near (𝓝[d.tube] p) x) (hy : Near (𝓝[d.tube] p) y)
    {r : Hy ℝ} (hr : Near (𝓝[>] (0 : ℝ)) r) :
    Ev (Leap r (dist y x / r) (Cone.ofSlice (h x)) (Cone.ofSlice (h y))) := by
  suffices Ev (∀ v, ‖v‖ = 1 → (Cone.ofSlice (h x)).causal v → r ≤ v 0 ∧
      (Cone.ofSlice (h y)).causal (tilt (dist y x / r) v)) from this.mono leap_unit
  refine ev_forall.mpr fun v => ev_imp.mpr fun hn => ev_imp.mpr fun hc => ?_
  obtain ⟨u, hu, hv⟩ := unit_near hn
  obtain ⟨m, hm, -, hlim⟩ := tracks_limit ht hp hs
  have hu' := Cone.causal_of_tendsto (hlim x hx).2.2.tendsto hv.tendsto hc
  have h0 := hm.sliced.causal_pos hu' hu
  have hjet : ∀ z : Hy (V 4), Near (𝓝[d.tube] p) z →
      JetAt .base 1 1 (fun w => bil (h w) v v) z := by
    intro z hz
    have hj := ht.bound z (.of_within hp hz)
    have hj' : JetAt .base 1 1 (fun _ => v) z := .const (Budget.bound_base.mpr
      ⟨1, one_pos, hn.mono (fun hn => by simp [hn])⟩)
    have hd : ContDiffAt ℝ (1 : ℕ) (fun w => bil w.1 w.2 w.2) (m, u) :=
      contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd
    exact (hj.prodMk hj').comp_left (.of_near hd ((hlim z hz).1.prodMk hv)) (.const 1)
  obtain ⟨C, _, hb⟩ := jet_lip d.convex_tube hjet hy hx
  have hl : Near (𝓝 (bil m u up)) (bil (h y) v up) :=
    (hlim y hy).1.tendsto.bil hv.tendsto tendsto_const_nhds
  have hneg : bil m u up < 0 := hm.sliced.good.bil_causal_time hu' hm.time hu
  have he := ((Near.const C).mul hr.of_within).ev_lt
    ((((Near.const (2 : ℝ)).mul (hv.apply 0)).mul hl).neg)
    (by rw [mul_zero, Left.neg_pos_iff]; exact mul_neg_of_pos_of_neg (mul_pos two_pos h0) hneg)
  filter_upwards [hr.mem_of_within, hr.of_within.ev_lt (hv.apply 0) h0, he, hc, hb,
    (hlim y hy).2.1] with i hi h0i hei hci hbi hmi
  change 0 < r at hi
  refine ⟨h0i.le, tilt_bound hmi (div_nonneg dist_nonneg hi.le) (hi.trans h0i).le ?_ hei.le⟩
  rw [mul_div_cancel₀ _ hi.ne']
  rw [Real.dist_eq] at hbi
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hci.1)).trans ((le_abs_self _).trans hbi)

def Hop (d : Drum) (h : V 4 → Mat 4 4) (r : ℝ) (y : V 4) : Prop :=
  ∀ x ∈ d.tube, dist y x ≤ r →
    Leap r (dist y x / r) (Cone.ofSlice (h x)) (Cone.ofSlice (h y))

lemma hop (hc : IsCompact K) (hs : K ⊆ d.tube) (ht : Tracks d g K h) :
    ∃ r : ℝ, 0 < r ∧ Ev (∀ y ∈ K, ∀ᶠ z in 𝓝[d.tube] y, Hop d h r z) := by
  have := d.cg_hood hc
  obtain ⟨S, hS, he⟩ := exists_set_of_near (l := 𝓝[>] (0 : ℝ) ×ˢ d.hood K)
    (fun z => Hop d h z.1 z.2) <| by
      intro z hz
      have hr := hz.map tendsto_fst
      obtain ⟨p, hp, hy⟩ := ((Drum.halo_iff hc).mpr (hz.map tendsto_snd)).within
      unfold Hop
      refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hd => ?_
      have hx' := hy.of_within.trans_dist
        (squeeze_zero' (.of_forall fun _ => dist_nonneg) hd hr.of_within.tendsto)
      exact leap_hy ht hp (hs hp) (hx'.within hx) hy hr
  obtain ⟨I, hI, U, hU, hs⟩ := mem_prod_iff.mp hS
  obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin hI)
  refine ⟨r, hr, he.mono fun h y hy => ?_⟩
  filter_upwards [Drum.mem_hood.mp hU y hy] with z hz using h (r, z) (hs ⟨hr', hz⟩)

def Tip (g : Lor (flat 4)) (h : V 4 → Mat 4 4) (ε : ℝ) (p : V 4) : Prop :=
  (g.cone p).Good ∧ g.causal p up ∧ Leap 0 ε (Cone.ofSlice (h p)) (g.cone p)

lemma tip (hc : IsCompact K) (hs : K ⊆ d.tube) (hg : Plumb d g K)
    (ht : Tracks d g K h) {ε : ℝ} (hε : 0 < ε) :
    Ev (∀ y ∈ K, ∀ᶠ z in 𝓝[d.tube] y, Tip g h ε z) := by
  obtain ⟨U, hu, he⟩ := Drum.halo_box hc (Tip g h ε) <| by
    intro x hx
    obtain ⟨p, hp, hx⟩ := hx.within
    obtain ⟨m, hm, hs', hm'⟩ := tracks_limit ht hp (hs hp)
    obtain ⟨hc, hd, ht⟩ := cone_cont hg hp (hs hp)
    have hc' := (hx.map hc).tendsto
    have hd' := hc'.eventually_good hd
    unfold Tip
    refine ev_and.mpr ⟨hd', ev_and.mpr ⟨?_, ?_⟩⟩
    · exact (hd'.and (hc'.eventually_time_const ht)).mono fun _ h => h.1.causal_of_time h.2
    · suffices Ev (∀ v, ‖v‖ = 1 → (Cone.ofSlice (h x)).causal v →
          0 ≤ v 0 ∧ (g.cone x).causal (tilt ε v)) from this.mono leap_unit
      refine ev_forall.mpr fun v => ev_imp.mpr fun hn => ev_imp.mpr fun hv => ?_
      obtain ⟨u, hu, hv'⟩ := unit_near hn
      have hu' := Cone.causal_of_tendsto (hm' x hx).2.2.tendsto hv'.tendsto hv
      have h0 := hm.sliced.causal_pos hu' hu
      have hu'' := hd.causal_add_time (hs' _ hu') (hd.time_smul (mul_pos hε h0) ht)
      have hv'' := hv'.add (((Near.const ε).mul (hv'.apply 0)).smul (Near.const up))
      filter_upwards [hc'.eventually_time hv''.tendsto hd hu'', hd',
        (hv'.apply 0).ev_pos h0] with i hi hdi h0i using ⟨h0i.le, hdi.causal_of_time hi⟩
  exact he.mono fun h y hy => mem_of_superset (Drum.mem_hood.mp hu y hy) (h ·)

lemma hop_tip {h : V 4 → Mat 4 4} {x y : V 4} {r ε b : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hh : Hop d h r y) (ht : Tip g h ε y)
    (hx : x ∈ d.tube) (hd : dist y x ≤ r)
    (hb : dist y x / r + 2 * ε ≤ b)
    (v : V 4) (hv : (Lor.ofSlice h).causal x v) :
    g.causal y (tilt b v) := by
  let a := dist y x / r
  obtain ⟨hs, hv'⟩ := hh x hx hd v hv
  have h0 := (mul_nonneg hr.le (norm_nonneg v)).trans hs
  have ha : a ≤ 1 := (div_le_one hr).mpr hd
  have he : 0 ≤ b - a - ε * (1 + a) := by
    change a + 2 * ε ≤ b at hb
    linarith only [hb, mul_le_mul_of_nonneg_left ha hε.le]
  have heq :
      tilt b v = tilt ε (tilt a v) + ((b - a - ε * (1 + a)) * v 0) • up := by
    rw [tilt, tilt, tilt_zero, tilt, add_assoc, add_assoc, ← add_smul, ← add_smul]
    congr 2
    ring
  rw [heq]
  exact ht.1.causal_add (ht.2.2 _ hv').2 (Cone.causal.smul ht.2.1 (mul_nonneg he h0))

/-! ## Signed time -/

inductive Way
  | pos
  | neg

namespace Way

def sign : Way → ℝ
  | pos => 1
  | neg => -1

def orient : Way → Lor (flat 4) → Lor (flat 4)
  | pos, g => g
  | neg, g => g.reverse

def time (w : Way) : V 4 →L[ℝ] ℝ :=
  w.sign • ContinuousLinearMap.proj 0

variable (w : Way)

lemma sign_abs : |w.sign| = 1 := by cases w <;> simp [sign]
lemma sign_sign : w.sign * w.sign = 1 := by cases w <;> simp [sign]

lemma time_eq (p : V 4) : w.time p = w.sign * p 0 := rfl

lemma pos_time (p : V 4) : pos.time p = p 0 := one_mul _
lemma neg_time (p : V 4) : neg.time p = -p 0 := neg_one_mul _

lemma time_abs (p : V 4) : |w.time p| = |p 0| := by
  rw [time_eq, abs_mul, sign_abs, one_mul]

lemma time_abs_of (hp : 0 < w.time p) : |p 0| = w.time p :=
  (time_abs ..).symm.trans (abs_of_pos hp)

lemma exists_of (hp : p 0 ≠ 0) : ∃ w : Way, 0 < w.time p := by
  rcases lt_or_gt_of_ne hp with h|h
  · exact ⟨neg, by rwa [neg_time, neg_pos]⟩
  · exact ⟨pos, by rwa [pos_time]⟩

lemma causal (g : Lor (flat 4)) (p v : V 4) :
    (w.orient g).causal p v ↔ g.causal p (w.sign • v) := by
  cases w with
  | pos => rw [sign, one_smul]; rfl
  | neg => rw [sign, neg_one_smul]; exact Cone.reverse_causal ..

lemma cone (hg : Plumb d g K) (hp : p ∈ K) (hs : p ∈ d.tube) :
    ContinuousWithinAt (w.orient g).cone d.tube p ∧
    ((w.orient g).cone p).Good ∧
    ((w.orient g).cone p).time (w.sign • up) := by
  obtain ⟨hc, hd, hu⟩ := cone_cont hg hp hs
  cases w with
  | pos => rw [sign, one_smul]; exact ⟨hc, hd, hu⟩
  | neg =>
    refine ⟨hc.cone_reverse, hd.reverse, (Cone.reverse_time ..).mpr ?_⟩
    rwa [sign, neg_one_smul, neg_neg]

lemma down (hd : DrainedTo d g K E) (hp : p ∈ K \ E) (ht : 0 < w.time p) :
    Down d (w.orient g) K p := by
  cases w with
  | pos => rw [pos_time] at ht; exact hd.pos _ hp ht
  | neg => rw [neg_time, neg_pos] at ht; exact hd.neg _ hp ht

end Way

/-! ## Short causal propagation -/

lemma down_step [Lor.PathCalc]
    (hd : Down d g K p) (hs : p ∈ d.tube)
    (hc : ContinuousWithinAt g.cone d.tube p) (hg : (g.cone p).Good)
    {v : V 4} (hv : (g.cone p).time v) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), K ∈ 𝓝[d.tube] (p - t • v) := by
  obtain ⟨U, hu, hd⟩ := hd
  have ht : ∀ᶠ z in 𝓝[d.tube] p ×ˢ 𝓝 v, g.causal z.1 z.2 :=
    let hl := hc.tendsto.comp (tendsto_fst (g := 𝓝 v))
    ((hl.eventually_good hg).and (hl.eventually_time tendsto_snd hg hv)).mono
      fun _ h => h.1.causal_of_time h.2
  obtain ⟨U', hu', V', hv', hc⟩ := mem_prod_iff.mp ht
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hu hu')
  have he : Tendsto (fun t : ℝ => p - t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).sub
      ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := v)))
  filter_upwards [self_mem_nhdsWithin, he (ball_mem_nhds p hr)] with t ht ht'
  change 0 < t at ht
  have hv'' : Tendsto (fun y => t⁻¹ • (p - y)) (𝓝 (p - t • v)) (𝓝 v) := by
    have : Continuous (fun y => t⁻¹ • (p - y)) := by fun_prop
    simpa only [sub_sub_cancel, inv_smul_smul₀ ht.ne'] using
      (this.continuousAt (x := p - t • v)).tendsto
  refine mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (inter_mem (isOpen_ball.mem_nhds ht') (hv'' hv')))) ?_
  rintro y ⟨hy, hy', hy''⟩
  have hi := (((convex_ball p r).inter d.convex_tube).segment_subset
    (show y ∈ _ from ⟨hy', hy⟩) (show p ∈ _ from ⟨mem_ball_self hr, hs⟩)).trans hr'
  exact hd y (.of_segment (hi.trans inter_subset_left) fun z hz =>
    ((g.cone z).causal_smul_iff (inv_pos.mpr ht)).mp
      (@hc (z, t⁻¹ • (p - y)) ⟨(hi hz).2, hy''⟩))

lemma speed_test {U : Set (V 4)} {x y : V 4} {r : ℝ} (hr : 0 < r) (w : Way)
    (hc : g.Causal U x y)
    (hv : ∀ z ∈ U, ∀ v, g.causal z v → r * ‖v‖ ≤ w.time v) :
    r * dist y x ≤ w.time y - w.time x := by
  obtain ⟨ℓ, hℓ, he⟩ := exists_dual_vector' ℝ (y - x)
  let L := w.time - r • ℓ
  change ℓ (y - x) = ‖y - x‖ at he
  rw [← map_sub, dist_eq_norm, ← he, ← sub_nonneg]
  change 0 ≤ L (y - x)
  rw [map_sub, sub_nonneg]
  refine hc.test_le (fun z hz => wTimeAt_of_fderiv L.contDiff.contDiffAt fun v h => ?_)
  rw [L.fderiv]
  have hi := ℓ.le_opNorm v
  rw [hℓ, one_mul, Real.norm_eq_abs] at hi
  exact sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) hr.le).trans (hv z hz v h))

lemma down_map [Lor.PathCalc] {g' : Lor (flat 4)} {L : Set (V 4)}
    (w : Way) {r : ℝ} (hr : 0 < r)
    (f : V 4 → V 4)
    (hd : Down d g K (f p))
    (hf : Tendsto f (𝓝[d.tube] p) (𝓝[d.tube] (f p)))
    (hv : ∀ᶠ z in 𝓝[d.tube] p, ∀ v, g'.causal z v → r * ‖v‖ ≤ w.time v)
    (hm : ∀ᶠ z in 𝓝[d.tube] p, ContDiffAt ℝ 1 f z ∧
      ∀ v, g'.causal z v → g.causal (f z) (fderiv ℝ f z v))
    (hl : ∀ᶠ z in 𝓝[d.tube] p, w.time z ≤ w.time p → f z ∈ K → z ∈ L) :
    Down d g' L p := by
  obtain ⟨U, hu, hd⟩ := hd
  refine ⟨_, ((hv.and hm).and hl).and (hf.eventually (eventually_mem_set.mpr hu)), fun y hy => ?_⟩
  have he := speed_test hr w hy (fun z hz => hz.1.1.1)
  refine hy.left_mem.1.2 (sub_nonneg.mp ((mul_nonneg hr.le dist_nonneg).trans he))
    (hd _ (hy.map (fun _ h => h.2)
      (fun _ h => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr h.1.1.2.1) ?_))
  intro z hz v h
  rw [jac_mulVec]
  exact hz.1.1.2.2 v h

/-! ## Growing region

Near the bottom we use a linearly tapered thickening.
Everywhere we add vertical segments, with allowance exponentially
decreasing as one goes up. The derivative of that allowance suffices
to absorb the error in the cone.

Additionally we thicken the stop set, using that as the new stop set.
-/

structure Size where
  r : ℝ
  ρ : ℝ
  pos : 0 < ρ
  lt : ρ < r

namespace Size

variable (s : Size)

lemma rpos : 0 < s.r := s.pos.trans s.lt

def δ : ℝ := s.r * s.ρ / (s.r + 1)

lemma δpos : 0 < s.δ :=
  div_pos (mul_pos s.rpos s.pos) (add_pos s.rpos one_pos)

lemma δeq : s.r * s.δ + s.δ = s.r * s.ρ := by
  rw [← add_one_mul, δ, mul_div_cancel₀ _ (add_pos s.rpos one_pos).ne']

lemma δle : s.δ ≤ s.ρ :=
  le_of_mul_le_mul_left ((le_add_of_nonneg_right s.δpos.le).trans s.δeq.le) s.rpos

def reach (t : ℝ) : ℝ :=
  s.δ * Real.exp (-(2 / s.r) * t)

lemma reach_pos (t : ℝ) : 0 < s.reach t :=
  mul_pos s.δpos (Real.exp_pos _)

lemma reach_anti : Antitone s.reach :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (div_pos two_pos s.rpos).le))) s.δpos.le

def span (p : V 4) := s.reach |p 0|

lemma cd_reach : ContDiff ℝ 1 s.reach :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

lemma continuous_span : Continuous s.span :=
  s.cd_reach.continuous.comp (continuous_apply 0).abs

lemma span_pos (p : V 4) : 0 < s.span p := s.reach_pos _

lemma span_le (p : V 4) : s.span p ≤ s.δ := by
  refine (s.reach_anti (abs_nonneg (p 0))).trans ?_
  rw [reach, mul_zero, Real.exp_zero, mul_one]

def Low (p q : V 4) : Prop :=
  s.r * dist p q + |p 0| ≤ s.r * s.ρ

def High (p q : V 4) : Prop :=
  sp q = sp p ∧ dist p q ≤ s.span p

lemma bound {q : V 4} (h : s.Low p q ∨ s.High p q) : dist p q ≤ s.ρ := by
  rcases h with h|h
  · exact le_of_mul_le_mul_left ((le_add_of_nonneg_right (abs_nonneg _)).trans h) s.rpos
  · exact h.2.trans ((s.span_le p).trans s.δle)

def fat (d : Drum) (E : Set (V 4)) : Set (V 4) :=
  cthickening s.ρ E ∩ d.tube

def extra (d : Drum) (K : Set (V 4)) : Set (V 4) :=
  {p | p ∈ d.tube ∧ ∃ q ∈ K, s.Low p q ∨ s.High p q}

def big (d : Drum) (K E : Set (V 4)) : Set (V 4) :=
  s.fat d E ∪ s.extra d K

lemma fat_mem : s.fat d E ∈ d.hood E :=
  inter_mem_inf (cthickening_mem_nhdsSet E s.pos) (mem_principal_self _)

lemma extra_sub : s.extra d K ⊆ s.fat d K := by
  rintro p ⟨hp, q, hq, h⟩
  exact ⟨mem_cthickening_of_dist_le _ _ _ _ hq (s.bound h), hp⟩

lemma big_sub (he : E ⊆ K) : s.big d K E ⊆ s.fat d K :=
  union_subset (inter_subset_inter_left _ (cthickening_subset_of_subset _ he)) s.extra_sub

lemma fat_compact (he : IsCompact E) : IsCompact (s.fat d E) :=
  he.cthickening.inter_right d.isClosed_tube

lemma extra_compact (hk : IsCompact K) : IsCompact (s.extra d K) := by
  let T := {z : V 4 × V 4 | s.Low z.1 z.2} ∪
    ({z : V 4 × V 4 | sp z.2 = sp z.1} ∩ {z | dist z.1 z.2 ≤ s.span z.1})
  have ht : IsClosed T :=
    (isClosed_le ((continuous_const.mul (continuous_fst.dist continuous_snd)).add
      ((continuous_apply _).comp continuous_fst).abs) continuous_const).union
      ((isClosed_eq (continuous_sp.comp continuous_snd) (continuous_sp.comp continuous_fst)).inter
      (isClosed_le (continuous_fst.dist continuous_snd) (s.continuous_span.comp continuous_fst)))
  have he : s.extra d K = Prod.fst '' ((s.fat d K ×ˢ K) ∩ T) := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, h⟩ := hp.2
      exact ⟨(p,q), ⟨⟨s.extra_sub hp, hq⟩, h⟩, rfl⟩
    · rintro ⟨⟨p,q⟩, ⟨⟨hp,hq⟩, h⟩, rfl⟩
      exact ⟨hp.2, q, hq, h⟩
  rw [he]
  exact (((s.fat_compact hk).prod hk).inter_right ht).image continuous_fst

lemma big_mem [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K) :
    s.big d K E ∈ d.hood K := by
  refine Drum.mem_hood.mpr fun p hp => ?_
  by_cases he : p ∈ E
  · exact mem_of_superset (Drum.mem_hood.mp s.fat_mem _ he) subset_union_left
  by_cases h0 : p 0 = 0
  · have hc : Continuous (fun x => s.r * dist x p + |x 0|) := by fun_prop
    have hm : s.r * dist p p + |p 0| < s.r * s.ρ := by
      simpa [h0] using mul_pos s.rpos s.pos
    filter_upwards [self_mem_nhdsWithin, hc.continuousWithinAt (Iic_mem_nhds hm)]
      with x hx hx' using Or.inr ⟨hx, p, hp, .inl hx'⟩
  obtain ⟨w, hw⟩ := Way.exists_of h0
  have hs := hd.sub hp
  obtain ⟨hc, hd', hv⟩ := w.cone hg hp hs
  have hstep := down_step (w.down hd ⟨hp, he⟩ hw) hs hc hd' hv
  obtain ⟨t, ht, ht', hK⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (s.span_pos p)).filter_mono nhdsWithin_le_nhds).and hstep)).exists
  let f (x : V 4) := x - t • w.sign • up
  have hf (x : V 4) : sp (f x) = sp x := by simp [f, up, sp_sub, sp_smul]
  have hl : Tendsto f (𝓝[d.tube] p) (𝓝[d.tube] (f p)) :=
    (continuousWithinAt_id.sub continuousWithinAt_const).tendsto_nhdsWithin
      (fun x hx => Drum.mem_tube.mpr (by change sp (f x) ∈ _; rw [hf x]; exact hx))
  filter_upwards [self_mem_nhdsWithin, hl hK,
    s.continuous_span.continuousWithinAt (Ici_mem_nhds ht')] with x hx hfx hxt
  refine Or.inr ⟨hx, f x, hfx, .inr ⟨hf x, ?_⟩⟩
  rwa [dist_eq_norm, show x - f x = _ from sub_sub_cancel x _, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, Real.norm_eq_abs, w.sign_abs, up_norm, mul_one, mul_one]

/-! ### Vertical shift map -/

variable (w : Way)

def slide (p q z : V 4) :=
  z + (q - p) - (s.reach (w.time z) - s.reach (w.time p)) • w.sign • up

lemma slide_eq (p q : V 4) : s.slide w p q p = q := by simp [slide]

lemma cd_slide (p q : V 4) : ContDiff ℝ 1 (s.slide w p q) :=
  (contDiff_id.add contDiff_const).sub
    (((s.cd_reach.comp w.time.contDiff).sub contDiff_const).smul contDiff_const)

lemma deriv_reach (t : ℝ) : HasDerivAt s.reach (-(2 * (s.reach t / s.r))) t := by
  have hd := (((hasDerivAt_id' t).const_mul (-(2 / s.r))).exp).const_mul s.δ
  rw [mul_one, ← mul_assoc] at hd
  rw [show -(2 * (s.reach t / s.r)) = s.reach t * (-(2 / s.r)) by ring]
  exact hd

lemma fderiv_slide (p q z v : V 4) :
    fderiv ℝ (s.slide w p q) z v = tilt (2 * (s.reach (w.time z) / s.r)) v := by
  have hd := ((hasFDerivAt_id z).add_const (q - p)).sub
    ((((s.deriv_reach _).comp_hasFDerivAt z w.time.hasFDerivAt).sub_const
      (s.reach (w.time p))).smul_const (w.sign • up))
  change HasFDerivAt (s.slide w p q) _ z at hd
  rw [hd.fderiv, tilt]
  generalize 2 * (s.reach (w.time z) / s.r) = b
  change v - (-b * w.time v) • w.sign • up = v + (b * v 0) • up
  rw [w.time_eq, smul_smul, neg_mul, neg_mul, neg_smul, sub_neg_eq_add, mul_assoc,
    mul_comm w.sign (v 0), mul_assoc, w.sign_sign, mul_one]

variable {q : V 4}

lemma sp_slide (hh : s.High p q) (z : V 4) : sp (s.slide w p q z) = sp z := by
  rw [slide, sp_sub, sp_add, sp_sub, hh.1, sp_smul, sp_smul, up, sp_tx]
  simp

lemma slide_high (hh : s.High p q) {z : V 4}
    (h0 : 0 < w.time z) (hz : w.time z ≤ w.time p) :
    s.High z (s.slide w p q z) := by
  refine ⟨s.sp_slide w hh z, ?_⟩
  have hb : ‖p - q‖ ≤ s.reach (w.time p) := by
    rw [← dist_eq_norm, ← w.time_abs_of (h0.trans_le hz)]
    exact hh.2
  rw [span, w.time_abs_of h0, dist_eq_norm, slide,
    show ∀ a b : V 4, z - (a - b) = z - a + b from fun _ _ => by abel,
    sub_add_eq_sub_sub,
    sub_self, zero_sub, neg_sub]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, up_norm, Real.norm_eq_abs, Real.norm_eq_abs,
    w.sign_abs, mul_one, mul_one, abs_of_nonneg (sub_nonneg.mpr (s.reach_anti hz))]
  linarith only [hb]

lemma high_time (hh : s.High p q) (hn : ¬s.Low p q) (ht : 0 < w.time p) :
    0 < w.time q := by
  by_contra! h
  have hb : |p 0| ≤ dist p q := by
    rw [w.time_abs_of ht]
    calc
      _ ≤ w.time p - w.time q := le_sub_iff_add_le.mpr (add_le_of_nonpos_right h)
      _ ≤ _ := by
        rw [← map_sub, dist_eq_norm]
        exact (le_abs_self _).trans ((w.time_abs _).le.trans (norm_le_pi_norm (p - q) 0))
  have hd := hh.2.trans (s.span_le p)
  exact hn ((add_le_add (mul_le_mul_of_nonneg_left hd s.rpos.le) (hb.trans hd)).trans s.δeq.le)

/-! ### Drainage -/

def Swift (g : Lor (flat 4)) (p : V 4) : Prop :=
  ∀ v, (w.orient g).causal p v → s.r * ‖v‖ ≤ w.time v

lemma down_low (hl : s.Low p q) (hq : q ∈ K) (ht : 0 < w.time p)
    (hs : ∀ᶠ z in 𝓝[d.tube] p, s.Swift w g z) :
    Down d (w.orient g) (s.big d K E) p := by
  have he : ∀ᶠ z in 𝓝[d.tube] p, 0 < w.time z :=
    w.time.continuous.continuousWithinAt (Ioi_mem_nhds ht)
  refine ⟨_, hs.and (he.and eventually_mem_nhdsWithin),
    fun y hy => .inr ⟨hy.left_mem.2.2, q, hq, .inl ?_⟩⟩
  have hi := speed_test s.rpos w hy (fun z hz => hz.1)
  rw [dist_comm] at hi
  unfold Low at hl ⊢
  rw [w.time_abs_of ht] at hl
  rw [w.time_abs_of hy.left_mem.2.1]
  have hb := mul_le_mul_of_nonneg_left (dist_triangle y p q) s.rpos.le
  rw [mul_add] at hb
  linarith only [hi, hl, hb]

variable {j : V 4 → Mat 4 4} {ε : ℝ}

lemma swift (hd : dist p q ≤ s.ρ) (hh : Hop d j s.r q) :
    ∀ᶠ z in 𝓝[d.tube] p, s.Swift w (Lor.ofSlice j) z := by
  rw [dist_comm] at hd
  have hc : Continuous (dist q) := continuous_const.dist continuous_id
  filter_upwards [hc.continuousWithinAt (Iic_mem_nhds (hd.trans_lt s.lt)),
    self_mem_nhdsWithin] with z hz hz' v hv
  have hi := (hh z hz' hz _ ((w.causal (Lor.ofSlice j) z v).mp hv)).1
  rw [norm_smul, Real.norm_eq_abs, w.sign_abs, one_mul] at hi
  rwa [w.time_eq]

lemma down_high [Lor.PathCalc] (hh : s.High p q) (ht : 0 < w.time p)
    (hs : ∀ᶠ z in 𝓝[d.tube] p, s.Swift w (Lor.ofSlice j) z)
    (hd : Down d (w.orient g) K q)
    (hε : 0 < ε) (hε' : 2 * ε < s.span p / s.r)
    (hm : ∀ᶠ y in 𝓝[d.tube] q, Hop d j s.r y ∧ Tip g j ε y) :
    Down d (w.orient (Lor.ofSlice j)) (s.big d K E) p := by
  let f := s.slide w p q
  have he : f p = q := s.slide_eq ..
  have hf : ContDiff ℝ 1 f := s.cd_slide ..
  have hc : Tendsto f (𝓝[d.tube] p) (𝓝[d.tube] (f p)) :=
    hf.continuous.continuousWithinAt.tendsto_nhdsWithin
      (fun z hz => Drum.mem_tube.mpr (by dsimp [f]; rw [s.sp_slide w hh]; exact hz))
  rw [← he] at hm hd
  refine down_map w s.rpos f hd hc hs ?_ ?_
  · have he' : dist (f p) p ≤ s.span p := by
      rw [he, dist_comm]
      exact hh.2
    have hd' : dist (f p) p < s.r :=
      (he'.trans ((s.span_le p).trans s.δle)).trans_lt s.lt
    have hgap : dist (f p) p / s.r + 2 * ε < 2 * (s.reach (w.time p) / s.r) := by
      rw [← w.time_abs_of ht, two_mul (s.reach _ / _)]
      exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right he' s.rpos.le) hε'
    have hl := (hf.continuous.dist continuous_id).continuousWithinAt (x := p) (s := d.tube)
    have hr := (s.cd_reach.continuous.comp w.time.continuous).continuousWithinAt
      (x := p) (s := d.tube)
    filter_upwards [self_mem_nhdsWithin, hc.eventually hm, hl (Iic_mem_nhds hd'),
      ((hl.tendsto.div_const _).add tendsto_const_nhds).eventually_lt
        (tendsto_const_nhds.mul (hr.tendsto.div_const _)) hgap] with z hz hz' hdz hgap
    refine ⟨hf.contDiffAt, fun v hv => ?_⟩
    unfold f
    rw [fderiv_slide, w.causal, ← tilt_smul]
    exact hop_tip s.rpos hε hz'.1 hz'.2 hz hdz hgap.le _ ((w.causal ..).mp hv)
  · filter_upwards [self_mem_nhdsWithin, w.time.continuous.continuousWithinAt
      (Ioi_mem_nhds ht)] with z hz ht' hz' hK
    exact .inr ⟨hz, _, hK, .inr (s.slide_high w hh ht' hz')⟩

lemma drain [Lor.PathCalc] (hd : DrainedTo d g K E)
    (hε : 0 < ε) (he : ∀ p ∈ s.extra d K, 2 * ε < s.span p / s.r)
    (hh : ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, Hop d j s.r y)
    (ht : ∀ q ∈ K, ∀ᶠ y in 𝓝[d.tube] q, Tip g j ε y) :
    DrainedTo d (Lor.ofSlice j) (s.big d K E) (s.fat d E) := by
  have hc := s.fat_compact (d := d) hd.stopCompact
  have h (w : Way) (p) (hp : p ∈ s.big d K E \ s.fat d E) (h0 : 0 < w.time p) :
      Down d (w.orient (Lor.ofSlice j)) (s.big d K E) p := by
    have hp' : p ∈ s.extra d K := hp.1.resolve_left hp.2
    obtain ⟨q, hq, h⟩ := hp'.2
    have hb := s.bound h
    have hs := s.swift w hb ((hh q hq).self_of_nhdsWithin (hd.sub hq))
    by_cases hl : s.Low p q
    · exact s.down_low w hl hq h0 hs
    have hn : q ∉ E :=
      fun he' => hp.2 ⟨mem_cthickening_of_dist_le _ _ _ _ he' hb, hp'.1⟩
    have hi := h.resolve_left hl
    exact s.down_high w hi h0 hs (w.down hd ⟨hq, hn⟩ (s.high_time w hi hl h0))
      hε (he p hp') ((hh q hq).and (ht q hq))
  exact ⟨hc.union (s.extra_compact hd.compact), fun _ hp => (s.big_sub hd.stopSub hp).2,
    hc, subset_union_left,
    fun p hp ht => h .pos p hp (by rwa [Way.pos_time]),
    fun p hp ht => h .neg p hp (by rwa [Way.neg_time, neg_pos])⟩

lemma margin (hc : IsCompact K) : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, 2 * ε < s.span p / s.r := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨p, _, hp⟩ := hc.exists_isMinOn hne s.continuous_span.continuousOn
  obtain ⟨a, ha, ha'⟩ := exists_between (div_pos (s.span_pos p) s.rpos)
  refine ⟨a/2, half_pos ha, fun q hq => ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact ha'.trans_le (div_le_div_of_nonneg_right (hp hq) s.rpos.le)

end Size

lemma fat_basis (hc : IsCompact K) {U : Set (V 4)} (hu : U ∈ d.hood K) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), cthickening ρ K ∩ d.tube ⊆ U := by
  obtain ⟨r, hr, hr'⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp (mem_inf_principal.mp hu)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr)] with ρ hρ p hp
  exact hr' (cthickening_mono hρ K hp.1) hp.2

lemma grow [Lor.PathCalc] {U O : Set (V 4)}
    (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K h)
    (hu : ∀ p ∈ K, U ∈ 𝓝[d.tube] p) (ho : ∀ p ∈ E, O ∈ 𝓝[d.tube] p) :
    ∃ L ⊆ U, ∃ F ⊆ O,
      Ev (DrainedTo d (Lor.ofSlice h) L F) ∧
      (∀ p ∈ K, L ∈ 𝓝[d.tube] p) ∧
      (∀ p ∈ E, F ∈ 𝓝[d.tube] p) := by
  obtain ⟨r, hr, hh⟩ := hop hd.compact hd.sub ht
  obtain ⟨ρ, hρ, hu', ho'⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and
      ((fat_basis hd.compact (Drum.mem_hood.mpr hu)).and
        (fat_basis hd.stopCompact (Drum.mem_hood.mpr ho)))).exists
  let s : Size := ⟨r, ρ, hρ.1, hρ.2⟩
  obtain ⟨ε, hε, he⟩ := s.margin (s.extra_compact (d := d) hd.compact)
  refine ⟨_, (s.big_sub hd.stopSub).trans hu', s.fat d E, ho', ?_,
    Drum.mem_hood.mp (s.big_mem hd hg), Drum.mem_hood.mp s.fat_mem⟩
  filter_upwards [hh, tip hd.compact hd.sub hg ht hε] with i hh ht
  exact s.drain hd hε he hh ht

/-! ## The inward condition -/

open PDE.Propagation
open Gate (currentDiv)
open MeasureTheory

def Side (K : Set (V 4)) (w : Way) :=
  K ∩ {p | 0 ≤ w.time p}

lemma side_compact (hc : IsCompact K) (w : Way) : IsCompact (Side K w) :=
  hc.inter_right (isClosed_le continuous_const w.time.continuous)

lemma ray_lim (p v : V 4) : Tendsto (fun t : ℝ => p - t • v) (𝓝[>] 0) (𝓝 p) := by
  have : Continuous (fun t : ℝ => p - t • v) := by fun_prop
  simpa using this.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto

variable {w : Way} {v : V 4}

lemma exit_dir (w : Way) (hg : Plumb d g K) (hp : p ∈ K) (hs : p ∈ d.tube) :
    ∃ u, ((w.orient g).cone p).time u ∧
      (p ∈ d.wall → d.conormal p ⬝ᵥ u < 0) := by
  obtain ⟨_, hc, ht⟩ := w.cone hg hp hs
  have he := tendsto_const_nhds.eventually_time (ray_lim _ (d.conormal p)) hc ht
  obtain ⟨t, ht, ht'⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨_, ht', fun h => ?_⟩
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, d.conormal_dot _ up,
    Drum.conormal_unit h, up, sp_tx, dotProduct_zero, smul_zero, smul_eq_mul, mul_one, sub_neg]
  exact ht

lemma ray_inside (hs : p ∈ d.tube) (hv : p ∈ d.wall → d.conormal p ⬝ᵥ v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), d.tube ∈ 𝓝 (p - t • v) := by
  by_cases hw : p ∈ d.wall
  swap
  · exact ray_lim p v (eventually_eventually_nhds.mpr (Drum.tube_mem_nhds hs hw))
  let f := d.depth ∘ sp
  have h0 : f p = 0 := Drum.mem_rim.mp hw
  have hf : DifferentiableAt ℝ f p :=
    (Drum.differentiableAt_depth' (Drum.depth_lt_width hw)).comp p (differentiable_sp p)
  have hv' : 0 < fderiv ℝ f p (-v) := by
    rw [map_neg, neg_pos]
    exact (Drum.fderiv_depth_sp hw _).trans_lt (hv hw)
  have hr : HasDerivAt (fun t : ℝ => p - t • v) (-v) 0 :=
    (show HasDerivAt (fun t : ℝ => t • v) v 0 from
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt).const_sub p
  have hd := (hf.hasFDerivAt).comp_hasDerivAt_of_eq 0 hr (by simp)
  filter_upwards [self_mem_nhdsWithin,
    hd.tendsto_slope_zero_right (Ioi_mem_nhds hv')] with t ht ht'
  have ht0 : 0 < t := ht
  change 0 < t⁻¹ * (f (p - (0+t) • v) - f (p - (0:ℝ) • v)) at ht'
  rw [zero_add, zero_smul, sub_zero, h0, sub_zero] at ht'
  obtain ⟨h, hn⟩ := Drum.diff_base.mpr (pos_of_mul_pos_right ht' (inv_pos.mpr ht0).le)
  exact Drum.tube_mem_nhds h hn

lemma step_inside [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hp : p ∈ K \ E) (ht : 0 < w.time p)
    (hv : ((w.orient g).cone p).time v)
    (hw : p ∈ d.wall → d.conormal p ⬝ᵥ v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p - t • v ∈ interior (Side K w) := by
  have hs := hd.sub hp.1
  obtain ⟨hc, hg', _⟩ := w.cone hg hp.1 hs
  have hl := (w.time.continuous.tendsto p).comp (ray_lim p v)
  filter_upwards [down_step (w.down hd hp ht) hs hc hg' hv,
    ray_inside hs hw, hl (Ioi_mem_nhds ht)] with t h hi ht'
  rw [nhdsWithin_eq_nhds.mpr hi] at h
  exact mem_interior_iff_mem_nhds.mpr
    (inter_mem h (w.time.continuous.continuousAt (Ici_mem_nhds ht')))

lemma side_dense [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hp : p ∈ K \ E) (ht : 0 < w.time p) :
    p ∈ closure (interior (Side K w)) := by
  obtain ⟨_, hv, hw⟩ := exit_dir w hg hp.1 (hd.sub hp.1)
  exact mem_closure_of_tendsto (ray_lim ..) (step_inside hd hg hp ht hv hw)

private lemma side_inward [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hp : p ∈ K \ E) (ht : 0 < w.time p)
    (hv : (w.orient g).causal p v)
    (hw : p ∈ d.wall → d.conormal p ⬝ᵥ v = 0) :
    Inward (Side K w) p (-v) := by
  have hs := hd.sub hp.1
  obtain ⟨u, hu, hu'⟩ := exit_dir w hg hp.1 hs
  have hc := (w.cone hg hp.1 hs).2.1
  unfold Inward
  refine mem_closure_of_tendsto (ray_lim (-v) u) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht' := hc.causal_add_time hv (hc.time_smul hr hu)
  have he := step_inside hd hg hp ht ht' (fun h => by
    rw [dotProduct_add, hw h, zero_add, dotProduct_smul]
    exact mul_neg_of_pos_of_neg hr (hu' h))
  rw [show -v - r • u = -(v + r • u) by abel]
  exact he.mono fun t h => by rw [smul_neg]; exact interior_subset h

/-! ## Weighted flux -/

/-- Regularity, cone condition and zero boundary flux. -/
structure Flux (d : Drum) (g : Lor (flat 4)) (J : V 4 → V 4) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 1 J p
  causal : g.causal p (J p)
  tangent : p ∈ d.wall → d.conormal p ⬝ᵥ J p = 0

variable {J : V 4 → V 4}

lemma flux_density (hg : Plumb d g K) (hp : p ∈ K) (hs : p ∈ d.tube)
    (hf : Flux d g J p) : 0 ≤ J p 0 := by
  obtain ⟨hu, he, -⟩ := (hg p hp).self_of_nhdsWithin hs
  apply hu.sliced.causal_nonneg
  rw [← he]
  exact hf.causal

def send (J : V 4 → V 4) (w : Way) (a : ℝ → ℝ) (x : V 4) : V 4 :=
  (-(w.sign * a (w.time x))) • J x

variable {a : ℝ → ℝ}

lemma send_cd (hf : Flux d g J p) (ha : ContDiffAt ℝ 1 a (w.time p)) :
    ContDiffAt ℝ 1 (send J w a) p :=
  ((contDiffAt_const.mul (ha.comp _ w.time.contDiff.contDiffAt)).neg).smul hf.cd

lemma send_div (hf : Flux d g J p) {b : ℝ} (ha : HasDerivAt a b (w.time p)) :
    currentDiv (send J w a) p =
      -b * J p 0 - w.sign * a (w.time p) * currentDiv J p := by
  have hd := ((ha.comp_hasFDerivAt p w.time.hasFDerivAt).const_mul w.sign).neg
  refine (Gate.currentDiv_smul hd.differentiableAt (hf.cd.differentiableAt one_ne_zero)).trans ?_
  rw [hd.fderiv]
  change -(w.sign * (b * (w.sign * J p 0))) + -(w.sign * a (w.time p)) * _ = _
  rw [mul_left_comm b, ← mul_assoc w.sign, w.sign_sign, one_mul, neg_mul, neg_mul,
    sub_eq_add_neg]

private lemma send_inward [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hp : p ∈ Side K w) (hf : Flux d g J p)
    (ha : 0 ≤ a (w.time p)) (he : p ∈ E → J p = 0)
    (hb : w.time p = 0 → J p = 0 ∨ a (w.time p) = 0) :
    Inward (Side K w) p (send J w a p) := by
  by_cases hz : J p = 0 ∨ a (w.time p) = 0
  · rcases hz with h|h <;> simpa [send, h] using Inward.zero hp
  unfold send
  rw [neg_smul]
  refine side_inward hd hg ⟨hp.1, fun h => hz (.inl (he h))⟩
    (hp.2.lt_of_ne (fun h => hz (hb h.symm))) ?_ ?_
  · rw [w.causal, smul_smul, ← mul_assoc, w.sign_sign, one_mul]
    exact Cone.causal.smul hf.causal ha
  · intro hw
    rw [dotProduct_smul, hf.tangent hw, smul_zero]

/-! ### Exact estimate -/

def weight (C t : ℝ) : ℝ := Real.exp (-(C + 2) * t)

lemma weight_pos (C t : ℝ) : 0 < weight C t := Real.exp_pos _

lemma weight_cd (C : ℝ) : ContDiff ℝ 1 (weight C) := (contDiff_const.mul contDiff_id).exp

lemma weight_deriv (C t : ℝ) :
    HasDerivAt (weight C) (weight C t * (-(C + 2))) t := by
  have hd := ((hasDerivAt_id' t).const_mul (-(C + 2))).exp
  rw [mul_one] at hd
  exact hd

lemma sign_mul_le (w : Way) (x : ℝ) : w.sign * x ≤ |x| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, w.sign_abs, one_mul]

lemma flux_zero (hg : Plumb d g K) (hp : p ∈ K) (hs : p ∈ d.tube)
    (hf : Flux d g J p) (hz : J p 0 = 0) : J p = 0 := by
  obtain ⟨hu, he, -⟩ := (hg p hp).self_of_nhdsWithin hs
  have hv : (Cone.ofSlice (g.mat p)).causal (J p) := by rw [← he]; exact hf.causal
  exact of_not_not fun hn => (hu.sliced.causal_pos hv hn).ne hz.symm

/-- The current argument. With a divergence bound relative to the
density, zero density propagates. The trace obstruction of
`PDE.Propagate.Proofs` lets one use arbitrary drained compact sets,
with no need to approximate boundaries by smooth ones. -/
lemma density_zero [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hf : ∀ p ∈ K, Flux d g J p) {C : ℝ}
    (hc : ∀ p ∈ K, |currentDiv J p| ≤ C * J p 0)
    (he : ∀ p ∈ E, J p 0 = 0) (hb : ∀ p ∈ K, p 0 = 0 → J p 0 = 0) :
    ∀ p ∈ K, J p 0 = 0 := by
  intro p hp
  by_cases hz : p 0 = 0
  · exact hb p hp hz
  by_cases hp' : p ∈ E
  · exact he _ hp'
  obtain ⟨w, hw⟩ := Way.exists_of hz
  let F := send J w (weight C)
  let D (x) := LinearMap.trace ℝ (V 4) (fderiv ℝ F x)
  have hF (x) (hx : x ∈ Side K w) : ContDiffAt ℝ 1 F x :=
    send_cd (hf x hx.1) (weight_cd C).contDiffAt
  have hI (x) (hx : x ∈ Side K w) : Inward (Side K w) x (F x) := by
    have hi := flux_zero hg hx.1 (hd.sub hx.1) (hf x hx.1)
    refine send_inward hd hg hx (hf x hx.1) (weight_pos ..).le
      (fun he' => hi (he _ he')) (fun hb' => .inl (hi (hb x hx.1 ?_)))
    rw [← abs_eq_zero, ← w.time_abs, hb', abs_zero]
  have hn (x) (hx : x ∈ K) := flux_density hg hx (hd.sub hx) (hf x hx)
  have hl (x) (hx : x ∈ Side K w) : weight C (w.time x) * J x 0 ≤ D x := by
    unfold D
    rw [trace_div ((hF x hx).differentiableAt one_ne_zero)]
    unfold F
    rw [send_div (hf x hx.1) (weight_deriv ..)]
    have hv : J x 0 ≤ (C + 2) * J x 0 - w.sign * currentDiv J x := by
      linarith only [hc x hx.1, hn x hx.1, sign_mul_le w (currentDiv J x)]
    refine (mul_le_mul_of_nonneg_left hv (weight_pos ..).le).trans_eq ?_
    ring
  have hD (x) (hx : x ∈ Side K w) : 0 ≤ D x :=
    (mul_nonneg (weight_pos ..).le (hn x hx.1)).trans (hl x hx)
  by_contra hn'
  have ht : 0 < J p 0 := (hn p hp).lt_of_ne (Ne.symm hn')
  have hm : {x | 0 < J x 0} ∈ 𝓝 p :=
    ((continuous_apply 0).continuousAt.comp (hf p hp).cd.continuousAt) (Ioi_mem_nhds ht)
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.mp (side_dense hd hg ⟨hp, hp'⟩ hw) _ hm
  have h0 : D x = 0 := trace_zero (side_compact hd.compact _) hI hF hD hx'
  exact (lt_of_lt_of_le (mul_pos (weight_pos ..) hx)
    ((hl x (interior_subset hx')).trans_eq h0)).false

/-! ### With error

We use a cutoff on time scale ε in the multiplier to set it to zero at
the bottom. The errors cost O(ε) in the divergence, provided the density
grows at most quadratically in time + ε.
-/

def loss (ε t : ℝ) : ℝ := ε ^ 2 / (t + ε) ^ 2
def cut (C ε t : ℝ) : ℝ := (1 - loss ε t) * weight C t

variable {ε C t : ℝ}

lemma loss_nonneg : 0 ≤ loss ε t := div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma loss_le (hε : 0 < ε) (ht : 0 ≤ t) : loss ε t ≤ 1 :=
  (div_le_one (pow_pos (add_pos_of_nonneg_of_pos ht hε) _)).mpr
    (pow_le_pow_left₀ hε.le (le_add_of_nonneg_left ht) _)

lemma cut_nonneg (hε : 0 < ε) (ht : 0 ≤ t) : 0 ≤ cut C ε t :=
  mul_nonneg (sub_nonneg.mpr (loss_le hε ht)) (weight_pos ..).le

lemma cut_zero (hε : 0 < ε) : cut C ε 0 = 0 := by
  rw [cut, loss, zero_add, div_self (pow_pos hε 2).ne', sub_self, zero_mul]

lemma loss_cd (ht : t + ε ≠ 0) : ContDiffAt ℝ 1 (loss ε) t :=
  contDiffAt_const.div ((contDiffAt_id.add contDiffAt_const).pow _) (pow_ne_zero _ ht)

lemma cut_cd (hε : 0 < ε) (ht : 0 ≤ t) : ContDiffAt ℝ 1 (cut C ε) t :=
  (contDiffAt_const.sub (loss_cd (add_pos_of_nonneg_of_pos ht hε).ne')).mul
    (weight_cd C).contDiffAt

lemma loss_deriv (ht : t + ε ≠ 0) :
    HasDerivAt (loss ε) (-(2 / (t + ε)) * loss ε t) t := by
  have hd := (hasDerivAt_const t (ε^2)).div
    (((hasDerivAt_id' t).add_const ε).pow 2) (pow_ne_zero _ ht)
  suffices (-(2 / (t + ε)) * loss ε t) = _ from this.symm ▸ hd
  simp only [loss, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply]
  field_simp
  ring

lemma cut_deriv (ht : t + ε ≠ 0) (C : ℝ) :
    HasDerivAt (cut C ε)
      (2 / (t + ε) * loss ε t * weight C t +
        (1 - loss ε t) * (weight C t * (-(C + 2)))) t := by
  have hd := (loss_deriv ht).const_sub 1
  rw [neg_mul, neg_neg] at hd
  exact hd.mul (weight_deriv ..)

lemma cut_bound (hc : 0 < C) (ht : 0 ≤ t) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {j r : ℝ} (hj : 0 ≤ j) (hsmall : j ≤ C * (t + ε) ^ 2)
    (hr : r ≤ C * (j + ε)) :
    j - 4 * C * ε ≤
      (1 - loss ε t) * ((C + 2) * j - r) - 2 / (t + ε) * (loss ε t * j) := by
  have hp := add_pos_of_nonneg_of_pos ht hε
  have h1 : loss ε t * j ≤ C * ε * ε := by
    refine (mul_le_mul_of_nonneg_left hsmall loss_nonneg).trans_eq ?_
    rw [loss, mul_comm C, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hp 2).ne']
    ring
  have he := mul_pos hc hε
  have h2 : loss ε t * j ≤ C * ε :=
    h1.trans (mul_le_of_le_one_right he.le hε1)
  have h3 : 2 / (t + ε) * (loss ε t * j) ≤ 2 * (C * ε) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) he.le)) two_pos.le
  have h4 : j - C * ε ≤ (C + 2) * j - r := by linarith only [hj, hr]
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left h4
    (sub_nonneg.mpr (loss_le hε ht))) h3)
  linarith only [h2, mul_nonneg (loss_nonneg (t := t) (ε := ε)) he.le]

structure Mild (d : Drum) (g : Lor (flat 4)) (J : V 4 → V 4) (C ε : ℝ) (p : V 4) : Prop where
  flux : Flux d g J p
  div : |currentDiv J p| ≤ C * (J p 0 + ε)
  low : J p 0 ≤ C * (|p 0| + ε)^2

lemma mild_lower (hc : 0 < C) (ht : 0 ≤ w.time p) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : Mild d g J C ε p) (hj : 0 ≤ J p 0) :
    weight C (w.time p) * J p 0 ≤ currentDiv (send J w (cut C ε)) p + 4 * C * ε := by
  have hp := add_pos_of_nonneg_of_pos ht hε
  have hs : J p 0 ≤ C * (w.time p + ε)^2 := by
    rw [← abs_of_nonneg ht, w.time_abs]
    exact hm.low
  have hb := cut_bound hc ht hε hε1 hj hs ((sign_mul_le w _).trans hm.div)
  have hw : weight C (w.time p) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht)
  rw [← sub_le_iff_le_add, send_div hm.flux (cut_deriv hp.ne' C)]
  calc
    _ ≤ weight C (w.time p) * (J p 0 - 4 * C * ε) := by
      rw [mul_sub]
      exact sub_le_sub_left (mul_le_of_le_one_left (by positivity) hw) _
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (weight_pos ..).le).trans_eq (by rw [cut]; ring)

lemma ball_bound [Lor.PathCalc] (d : Drum) (K : Set (V 4)) (w : Way) (hc : 0 < C) :
    ∃ A : ℝ, ∀ {g : Lor (flat 4)} {J : V 4 → V 4} {ε r L : ℝ} {p : V 4},
      Drained d g K → Plumb d g K →
      0 < ε → ε ≤ 1 → (∀ x ∈ K, Mild d g J C ε x) →
      0 ≤ r → closedBall p r ⊆ Side K w →
      (∀ x ∈ closedBall p r, L ≤ weight C (w.time x) * J x 0) →
      r^4 * L ≤ A * ε := by
  let S := Side K w
  let μ : Measure (V 4) := Measure.addHaar
  let H := μ.real (closedBall 0 1)
  refine ⟨μ.real S * (4 * C) / H, ?_⟩
  intro g J ε r L p hd hg hε hε1 hm hr hsub hL
  have hS : IsCompact S := side_compact hd.compact _
  let F := send J w (cut C ε)
  have hF (x) (hx : x ∈ S) : ContDiffAt ℝ 1 F x :=
    send_cd (hm x hx.1).flux (cut_cd hε hx.2)
  have hI (x) (hx : x ∈ S) : Inward S x (F x) :=
    send_inward hd.toEmpty hg hx (hm x hx.1).flux
      (cut_nonneg hε hx.2) (fun h => h.elim) (fun h => .inr (h.symm ▸ cut_zero hε))
  let D (x) := LinearMap.trace ℝ (V 4) (fderiv ℝ F x)
  let R := 4 * C * ε
  have hi : IntegrableOn D S μ := by
    refine ContinuousOn.integrableOn_compact hS fun x hx => ?_
    exact (((LinearMap.trace ℝ (V 4)).comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional.continuousAt.comp
        ((hF x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hi' : IntegrableOn (fun _ => R) S μ := continuousOn_const.integrableOn_compact hS
  have hi'' : IntegrableOn (fun x => D x + R) S μ := hi.add hi'
  have hj (x) (hx : x ∈ S) := flux_density hg hx.1 (hd.sub hx.1) (hm x hx.1).flux
  have hl (x) (hx : x ∈ S) : weight C (w.time x) * J x 0 ≤ D x + R := by
    unfold D
    rw [trace_div ((hF x hx).differentiableAt one_ne_zero)]
    exact mild_lower hc hx.2 hε hε1 (hm x hx.1) (hj x hx)
  have hn (x) (hx : x ∈ S) : 0 ≤ D x + R :=
    (mul_nonneg (weight_pos ..).le (hj x hx)).trans (hl x hx)
  have hH : 0 < H :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  rw [div_mul_eq_mul_div, le_div_iff₀ hH]
  calc
    _ = ∫ _ in closedBall p r, L ∂μ := by
      have : Module.finrank ℝ (V 4) = 4 := by simp [V]
      rw [setIntegral_const, smul_eq_mul, μ.addHaar_real_closedBall' p hr, this]
      exact mul_right_comm ..
    _ ≤ ∫ x in closedBall p r, D x + R ∂μ :=
      setIntegral_mono_on (continuousOn_const.integrableOn_compact (isCompact_closedBall ..))
        (hi''.mono_set hsub) measurableSet_closedBall
        (fun x hx => (hL x hx).trans (hl x (hsub hx)))
    _ ≤ ∫ x in S, D x + R ∂μ :=
      setIntegral_mono_set hi'' (ae_restrict_of_forall_mem hS.measurableSet hn)
        (.of_forall fun _ hx => hsub hx)
    _ ≤ _ := by
      rw [integral_add hi hi', setIntegral_const, mul_assoc (μ.real S)]
      exact add_le_of_nonpos_left (trace_integral μ hS hI hF)

/-! ## Transfer from halos -/

lemma grow_inside [Lor.PathCalc] (hd : DrainedTo d g K E)
    (hg : Plumb d g K) (ht : Tracks d g K h)
    (P Q : Hy (V 4 → Prop))
    (hp : ∀ p : Hy (V 4), d.Halo K p → Ev (P p))
    (hq : ∀ p : Hy (V 4), d.Halo E p → Ev (Q p)) :
    ∃ L ∈ d.hood K, ∃ F ∈ d.hood E,
      Ev (DrainedTo d (Lor.ofSlice h) L F ∧ Plumb d (Lor.ofSlice h) L ∧
        (∀ p ∈ L, P p) ∧ (∀ p ∈ F, Q p)) := by
  let Nice : Hy (V 4 → Prop) := fun p => Upright (h p) ∧ ContinuousAt h p
  have hn (p : Hy (V 4)) (hp : d.Halo K p) : Ev (Nice p) := by
    obtain ⟨a, ha, ha'⟩ := hp.within
    obtain ⟨_, _, _, hi⟩ := tracks_limit ht ha (hd.sub ha)
    filter_upwards [(hi p ha').2.1, (ht.bound p hp).cd] with _ hu hc
      using ⟨hu, hc.continuousAt⟩
  obtain ⟨U, hu, hu'⟩ := Drum.halo_box hd.compact
    (fun p => P p ∧ ∀ᶠ x in 𝓝[d.tube] p, Nice x)
    (fun p hx => ev_and.mpr ⟨hp p hx, hx.germ Nice hn⟩)
  obtain ⟨V, hv, hv'⟩ := Drum.halo_box hd.stopCompact Q hq
  obtain ⟨L, hl, F, hf, he, hl', hf'⟩ :=
    grow hd hg ht (Drum.mem_hood.mp hu) (Drum.mem_hood.mp hv)
  refine ⟨L, Drum.mem_hood.mpr hl', F, Drum.mem_hood.mpr hf', ?_⟩
  filter_upwards [he, hu', hv'] with i he hu hv
  exact ⟨he, (fun p hx => (hu p (hl hx)).2.mono fun _ h => ⟨h.1, rfl, h.2.continuousWithinAt⟩),
    (fun p hx => (hu p (hl hx)).1), fun p hx => hv p (hf hx)⟩

lemma transfer [Lor.PathCalc] (hd : DrainedTo d g K E)
    (hg : Plumb d g K) (ht : Tracks d g K h)
    (P Q R : Hy (V 4 → Prop))
    (hp : ∀ p : Hy (V 4), d.Halo K p → Ev (P p))
    (hq : ∀ p : Hy (V 4), d.Halo E p → Ev (Q p))
    (hi : Ev (∀ L F, DrainedTo d (Lor.ofSlice h) L F → Plumb d (Lor.ofSlice h) L →
      (∀ p ∈ L, P p) → (∀ p ∈ F, Q p) → ∀ p ∈ L, R p)) :
    ∀ p : Hy (V 4), d.Halo K p → Ev (R p) := by
  obtain ⟨_, hl, _, _, he⟩ := grow_inside hd hg ht P Q hp hq
  intro p hp
  filter_upwards [he, hi, hp.near_hood.mem hl] with i he hi hp
  exact hi _ _ he.1 he.2.1 he.2.2.1 he.2.2.2 _ hp

lemma grow_only [Lor.PathCalc] (hd : Drained d g K)
    (hg : Plumb d g K) (ht : Tracks d g K h)
    (P : Hy (V 4 → Prop)) (hp : ∀ p : Hy (V 4), d.Halo K p → Ev (P p)) :
    ∃ L ∈ d.hood K,
      Ev (Drained d (Lor.ofSlice h) L ∧ Plumb d (Lor.ofSlice h) L ∧ ∀ p ∈ L, P p) := by
  obtain ⟨L, hl, F, _, he⟩ := grow_inside hd.toEmpty hg ht P (fun _ => False) hp
    (fun _ hp => by obtain ⟨_, h, _⟩ := hp.near; exact h.elim)
  refine ⟨L, hl, he.mono ?_⟩
  rintro i ⟨hd, hg, hp, hf⟩
  have : F = ∅ := subset_empty_iff.mp (fun x hx => (hf x hx).elim)
  exact ⟨drainedTo_empty.mp (this ▸ hd), hg, hp⟩

/-- Uniformization on any filter of points (e.g. near a compact set). -/
lemma ratio {l : Filter (V 4)} [l.IsCountablyGenerated] (u v : Hy (V 4 → ℝ))
    (hu : ∀ p : Hy (V 4), Near l p → u p ≲ v p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Hy (V 4), Near l p → Ev (|u p| ≤ C * |v p|) := by
  obtain ⟨C, hc, he⟩ := stencil_const u v hu
  exact ⟨C, hc, fun p hp => stencil_here (P := fun x => Ev (|u x| ≤ C * |v x|)) he hp⟩

lemma density_pointwise [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hf : ∀ p ∈ K, Flux d g J p)
    (hc : ∀ p : Hy (V 4), Ev (p ∈ K) → currentDiv J p ≲ J p 0)
    (he : ∀ p ∈ E, J p 0 = 0) (hb : ∀ p ∈ K, p 0 = 0 → J p 0 = 0) :
    ∀ p ∈ K, J p 0 = 0 := by
  obtain ⟨C, _, hv⟩ := ratio (l := 𝓟 K) (currentDiv J) (fun p => J p 0)
    (fun p hp => hc p (hp.mem (mem_principal_self K)))
  refine density_zero hd hg hf (C := C) ?_ he hb
  intro p hp
  have hn := flux_density hg hp (hd.sub hp) (hf p hp)
  rw [← abs_of_nonneg hn]
  exact ev_const.mp (hv p (fun s hs => (show Ev (p ∈ s) from ev_const.mpr (hs hp))))

/-! ## Approximate transfer -/

variable {σ : Hy ℝ}

lemma mild_grow [Lor.PathCalc] (hd : Drained d g K)
    (hg : Plumb d g K) (ht : Tracks d g K h) (j : Hy (V 4 → V 4))
    (hf : ∀ p : Hy (V 4), d.Halo K p → Ev (Flux d (Lor.ofSlice h) j p))
    (hc : ∀ p : Hy (V 4), d.Halo K p → currentDiv j p ≲ j p 0 + σ ^ 16)
    (hl : ∀ p : Hy (V 4), d.Halo K p → j p 0 ≲ (|p 0| + σ ^ 16)^2) :
    ∃ C : ℝ, 0 < C ∧ ∃ L ∈ d.hood K,
      Ev (Drained d (Lor.ofSlice h) L ∧ Plumb d (Lor.ofSlice h) L ∧
        ∀ p ∈ L, Mild d (Lor.ofSlice h) j C (σ^16) p) := by
  have := d.cg_hood hd.compact
  obtain ⟨C, hC, hc⟩ := ratio (currentDiv j) (fun p => j p 0 + σ ^ 16)
    (fun p hp => hc p ((Drum.halo_iff hd.compact).mpr hp))
  obtain ⟨B, _, hl⟩ := ratio (fun p => j p 0) (fun p => (|p 0| + σ ^ 16)^2)
    (fun p hp => hl p ((Drum.halo_iff hd.compact).mpr hp))
  refine ⟨max C B, hC.trans_le (le_max_left ..), grow_only hd hg ht _ ?_⟩
  intro p hp
  obtain ⟨a, ha, ha'⟩ := hp.within
  obtain ⟨_, _, _, hu⟩ := tracks_limit ht ha (hd.sub ha)
  filter_upwards [hf p hp, hc p hp.near_hood, hl p hp.near_hood,
      (hu p ha').2.1] with i hf hc hl hu
  have hn := hu.sliced.causal_nonneg hf.causal
  have hn' : 0 ≤ j p 0 + σ ^ 16 := add_nonneg hn (by positivity)
  rw [abs_of_nonneg hn'] at hc
  rw [abs_of_nonneg hn, abs_of_nonneg (sq_nonneg _)] at hl
  exact ⟨hf, hc.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn'),
    hl.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩

lemma side_ball {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ w.time p) (hs : closedBall p (2*r) ⊆ K) :
    ∃ q : V 4, closedBall q r ⊆ Side K w ∩ closedBall p (2*r) := by
  let q := p + r • w.sign • up
  have hd : dist q p = r := by
    rw [dist_eq_norm, show q - p = _ from add_sub_cancel_left .., norm_smul, norm_smul,
      up_norm, Real.norm_eq_abs, Real.norm_eq_abs, w.sign_abs, mul_one, mul_one, abs_of_nonneg hr]
  have hq : w.time q = w.time p + r := by
    rw [show q = _ + _ from rfl, map_add, map_smul, map_smul, w.time_eq up]
    rw [show up 0 = 1 by rfl, mul_one, smul_eq_mul, smul_eq_mul, w.sign_sign, mul_one]
  refine ⟨q, fun x hx => ?_⟩
  have hx' : x ∈ closedBall p (2*r) := (dist_triangle x q p).trans (by
    rw [hd, two_mul]; exact add_le_add (mem_closedBall.mp hx) le_rfl)
  refine ⟨⟨hs hx', ?_⟩, hx'⟩
  have hb : w.time q - w.time x ≤ r := by
    rw [← map_sub]
    calc
      _ ≤ |(q - x) 0| := (le_abs_self _).trans (w.time_abs _).le
      _ ≤ dist q x := by rw [dist_eq_norm]; exact norm_le_pi_norm (q - x) 0
      _ ≤ _ := (dist_comm ..).le.trans hx
  change 0 ≤ w.time x
  linarith only [ht, hb, hq]

lemma near_zero (h : σ ≺ 1) : Near (𝓝 (0 : ℝ)) σ := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.lt_mul hε] with i hi
  simpa only [Real.dist_eq, sub_zero, abs_one, mul_one] using hi

lemma near_ball {p : Hy (V 4)} {r : Hy ℝ} {x : V 4} (hp : Near (𝓝 x) p)
    (hr : Near (𝓝 (0 : ℝ)) r) {q : Hy (V 4)} (hq : Ev (dist p q ≤ r)) :
    Near (𝓝 x) q :=
  hp.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) hq hr.tendsto)

/-- Approximate density discharge (without wall). In brief, thicken
the compact and run the approximate current argument with cutoff.
On each ball of radius σ² inside this compact (on one side of zero)
there is a point with density O(σ²); conclude by Lipschitz control. -/
lemma density_small [Lor.PathCalc] (hd : Drained .space g K)
    (hg : Plumb .space g K) (ht : Tracks .space g K h)
    (hσ : σ ≺ 1) (hp : Ev (0 < σ))
    (j : Hy (V 4 → V 4))
    (hf : ∀ p : Hy (V 4), Drum.space.Halo K p → Ev (Flux .space (Lor.ofSlice h) j p))
    (hc : ∀ p : Hy (V 4), Drum.space.Halo K p → currentDiv j p ≲ j p 0 + σ ^ 16)
    (hl : ∀ p : Hy (V 4), Drum.space.Halo K p → j p 0 ≲ (|p 0| + σ ^ 16)^2)
    (hj : ∀ p : Hy (V 4), Drum.space.Halo K p → JetAt .base 1 1 j p) :
    ∀ p : Hy (V 4), Drum.space.Halo K p → j p 0 ≲ σ ^ 2 := by
  obtain ⟨C, hC, L, hL, he⟩ := mild_grow hd hg ht j hf hc hl
  intro p hk
  obtain ⟨x, hx, hx'⟩ := hk.near
  obtain ⟨w, hw⟩ : ∃ w : Way, Ev (0 ≤ w.time p) := by
    rcases ev_or.mp (show Ev (0 ≤ p 0 ∨ p 0 ≤ 0) from .of_forall (le_total ..)) with h|h
    · exact ⟨.pos, by simpa only [Way.pos_time]⟩
    · exact ⟨.neg, by simpa only [Way.neg_time, neg_nonneg]⟩
  have h0 := near_zero hσ
  have hr : Near (𝓝 (0 : ℝ)) (2 * σ ^ 2) := by
    simpa using (Near.const (2 : ℝ)).mul (h0.pow 2)
  obtain ⟨A, hA⟩ := ball_bound Drum.space L w hC
  have ha : Ev (A * σ ^ 6 < 1) :=
    ((Near.const A).mul (h0.pow 6)).ev_lt (Near.const _) (by simp)
  have h1 : Ev (σ ^ 16 < 1) := (h0.pow 16).ev_lt (Near.const _) (by simp)
  have hs : Ev (∀ q ∈ closedBall p (2 * σ ^ 2), q ∈ L) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    exact (near_ball hx' hr (hq.mono fun h => (dist_comm ..).le.trans h)).mem
      (by simpa using Drum.mem_hood.mp hL x hx)
  have hv : Ev (∃ q, dist p q ≤ 2 * σ ^ 2 ∧
      0 ≤ j q 0 ∧ weight C (w.time q) * j q 0 ≤ σ ^ 2) := by
    filter_upwards [he, hp, hw, hs, ha, h1] with i he hp hw hs ha h1
    obtain ⟨q, hq⟩ := side_ball (sq_nonneg σ) hw (fun z => hs z)
    by_contra hn
    have hb := hA he.1 he.2.1 (pow_pos hp 16) h1.le he.2.2 (sq_nonneg σ)
      (hq.trans inter_subset_left) (L := σ ^ 2) (fun z hz => le_of_not_gt (fun hb => by
        have hz' := (hq hz).1.1
        exact hn ⟨z, (dist_comm ..).le.trans (hq hz).2,
          flux_density he.2.1 hz' (he.1.sub hz') (he.2.2 z hz').flux, hb.le⟩))
    refine (mul_lt_mul_of_pos_right ha (pow_pos hp 10)).not_ge ?_
    rw [one_mul, mul_assoc, ← pow_add]
    rw [← pow_mul, ← pow_add] at hb
    exact hb
  obtain ⟨q, hq⟩ := ev_exists.mp hv
  have hq' := near_ball hx' hr (hq.mono fun h => h.1)
  let m := weight C (w.time x) / 2
  have hm : 0 < m := half_pos (weight_pos ..)
  have hg : Ev (m < weight C (w.time q)) := (Near.const m).ev_lt
    (hq'.map_nhds ((weight_cd C).continuous.continuousAt.comp w.time.continuous.continuousAt))
    (half_lt_self (weight_pos ..))
  obtain ⟨D, hD, hv⟩ := jet_lip Drum.space.convex_tube
    (fun z hz => hj z (.of_within hx hz)) (hx'.within hk.mem) (hq'.within (.of_forall trivial))
  refine .of_at (D * 2 + m⁻¹) ?_
  filter_upwards [hq, hg, hv] with i hq hg hv
  have hlow : j q 0 ≤ m⁻¹ * σ ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀' hm]
    exact (mul_le_mul_of_nonneg_right hg.le hq.2.1).trans hq.2.2
  rw [abs_of_nonneg (sq_nonneg σ), add_mul, mul_assoc]
  calc
    _ ≤ |j p 0 - j q 0| + |j q 0| := by simpa using abs_add_le (j p 0 - j q 0) (j q 0)
    _ ≤ _ := add_le_add
      ((show _ ≤ dist (j p) (j q) by rw [dist_eq_norm]; exact norm_le_pi_norm (j p - j q) 0).trans
        (hv.trans (mul_le_mul_of_nonneg_left hq.1 hD.le)))
      ((abs_of_nonneg hq.2.1).le.trans hlow)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Dispatch
