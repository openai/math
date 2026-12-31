module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Alignment.Alignment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConnectorDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEMode
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Keeping track of black marks

Here we prove `Alignment.API` (see `Alignment` for the statement). This is for using the
existence construction twice, before and after perturbation. The purpose is to synchronize
the black status of some points between the local stability argument and the lead-in to a
long strip: there's no common coordinate system, nor are we assuming black status itself
stable. Instead we build an **open marking test**.

## The test

A token picks a label on the marking and a specific continuous input or *helm signal* on
some compact interval [0, T]. Intrinsically drive as follows:

* Start at the marking label with frame F consisting of future unit normal then
  three coordinate tangents.
* Velocity = F • signal; frame parallel.

This is an ODE, unique as long as it runs; the motion needn't be causal. A point tests
warm if the drive runs and ends in the chronological past of the point. Perform the test with
a set of tokens (here finite) and declare *hot* iff warm for any of them.

Obviously openness uses only stability of finite runs. For `Test.stable`,
use the base global chart for both the drive and the strict inequality. Chronology transfers
by short chords; the drive transfers by stability in coordinates. Run the ODE in coordinates;
its image is the prescribed drive by local isometry invariance, including normal and marking
tangent identification.

## Selecting tokens at the reference geometry

Shoot to a point y of the halo, just chronologically before a core target and in the same
route component. Start at an anchor accessible from this component. Plan the drive in the
middle and far coordinates:

* First a straight vertical segment from marking to gate;
* At the gate transfer frame *and velocity* using the identification that matches the
  gate bases (normal, spatial tangents). This sends the positive-height velocity to one with
  negative far-height derivative.
* Then take a C¹ path to y with that transferred initial derivative, staying in the route
  except at the gate. Use the inward neighborhood and accessibility. (Reachability by such
  a path, eventually stationary, propagates inside open balls.)

Solve for the signal by parallel transport on each side: this gives a single continuous
signal. This prescription uses no actual seam extension or even compatibility of the
reference metrics.

## Robust replay

In realizations the chart hypotheses may hold only eventually on compact sets; on walls
the convergence need only be one-sided. In the drive ODE coefficients retract the position
argument by clipping its height at such walls, to have ambient stability. In the reference
limit this does not change the solution along its prescribed piece of run. Metric convergence
is only C¹: for the ODE stability we use uniform-on-compacts convergence of RHS near the
trajectory; individual local Lipschitz-in-state estimates, but no uniform Lipschitz bound.
Bootstrap on a tube by Gronwall, and allow a varying launch time in the second chart.

In the first chart the run hits the gate at times converging to the reference hit, by
transversality (using ambient stability for the slightly extended time interval). In the
second chart velocity at the reference start points inward, so also at the moving start. Thus
each part of the trajectory is carried by chart isometries up to and including this one seam.
The transferred frame is the right one because of label agreement in a neighborhood in the
gate: local isometry invariance matches the bases. Transfer converges because computed solely
from the two local metrics.

Therefore for each shot, eventually it arrives in mission coordinates at the far-chart
image of a point tending to y. Thus it arrives in the image of a fixed compact neighborhood
of y in the halo. Strict chronology persists too, including with moving core target. Use
finitely many shots to cover the core. Uniqueness of drives means every hot point must
actually be in the chronological future of one of the arrivals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Joint.Recut.Alignment
open SmoothBranching SmoothBranching.Cone.Extensions SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology

/-! ## ODE stability with C⁰ convergence near a trajectory -/

section
namespace Control

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ × E → E} {c : ℝ → E} {I : Set ℝ} {s : ℝ} {x : E}

def evo (v : ℝ × E → E) := ode {q | OdeAt v q} v

lemma good [ProperSpace E] (v : ℝ × E → E) : (evo v).Good :=
  ode_good (isOpen_iff_mem_nhds.mpr fun _ hp => OdeAt.eventually hp) fun _ hp => hp

def tube (I : Set ℝ) (c : ℝ → E) (r : ℝ) : Set (ℝ × E) :=
  {q | q.1 ∈ I ∧ dist q.2 (c q.1) ≤ r}

omit [NormedSpace ℝ E] in
lemma tube_compact [ProperSpace E] (hI : IsCompact I) (hc : ContinuousOn c I)
    (r : ℝ) : IsCompact (tube I c r) := by
  let f (q : ℝ × E) := (q.1, q.2 + c q.1)
  have : tube I c r = f '' (I ×ˢ closedBall 0 r) := by
    ext ⟨t, y⟩
    constructor
    · rintro ⟨ht, hy⟩
      refine ⟨(t, y - c t), ⟨ht, ?_⟩, by simp [f]⟩
      simpa [dist_eq_norm] using hy
    · rintro ⟨⟨t', z⟩, ⟨ht, hz⟩, h⟩
      simp [f] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨ht, ?_⟩
      simpa [dist_eq_norm] using hz
  rw [this]
  exact (hI.prod (isCompact_closedBall ..)).image_of_continuousOn
    (continuousOn_fst.prodMk (continuousOn_snd.add (hc.comp continuousOn_fst fun _ h => h.1)))

lemma spread {A B : Type*} [TopologicalSpace B] {K : Set B} (hK : IsCompact K)
    {l : Filter A} {P : A → B → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y := by
  obtain ⟨U, hU, W, hW, he⟩ := mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall h)
  filter_upwards [hU] with a ha using fun y hy => @he (a, y) ⟨ha, subset_of_mem_nhdsSet hW hy⟩

omit [NormedSpace ℝ E] in
lemma tube_lip (hI : IsCompact I) (hc : ContinuousOn c I)
    (hv : ∀ t ∈ I, OdeAt v (t, c t))
    {P : ℝ × E → Prop} (hP : ∀ t ∈ I, ∀ᶠ q in 𝓝 (t, c t), P q) :
    ∃ r > 0, ∃ L ≥ (0 : ℝ), ∀ t ∈ I, ∀ y, dist y (c t) ≤ r →
      P (t, y) ∧ dist (v (t, y)) (v (t, c t)) ≤ L * dist y (c t) := by
  let K := (fun t => (t, c t)) '' I
  have hK : IsCompact K := hI.image_of_continuousOn (continuousOn_id.prodMk hc)
  let l := 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ)
  have : ∀ᶠ a in l, ∀ q ∈ K, ∀ y, dist y q.2 ≤ a.1 →
      P (q.1, y) ∧ dist (v (q.1, y)) (v q) ≤ a.2 * dist y q.2 := by
    refine spread hK ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨A, hA, -, L, hL⟩ := hv t ht
    obtain ⟨r, hr, hm⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hA (hP t ht))
    have ev : ∀ᶠ a in l, a.1 < r / 2 ∧ (L : ℝ) ≤ a.2 :=
      (tendsto_fst.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr)))).and
        (tendsto_snd.eventually (eventually_ge_atTop _))
    filter_upwards [ev.prod_inl _, tendsto_snd (ball_mem_nhds _ (half_pos hr))] with
      ⟨a, q⟩ ⟨ha, hb⟩ hq
    change a.1 < _ at ha
    change dist q (t, c t) < r / 2 at hq
    intro y hy
    have hd : dist (q.1, y) q = dist y q.2 := by simp [Prod.dist_eq]
    have hm' := hm (mem_closedBall.mpr ((dist_triangle (q.1, y) q (t, c t)).trans
      (by simpa [hd] using (add_halves r ▸ add_le_add (hy.trans ha.le) hq.le))))
    exact ⟨hm'.2, ((hL q.1).dist_le_mul _ hm'.1 q.2
      (hm (mem_closedBall.mpr (by linarith))).1).trans
        (mul_le_mul_of_nonneg_right hb dist_nonneg)⟩
  obtain ⟨a, ha, hr, hL⟩ := (this.and ((tendsto_fst.eventually self_mem_nhdsWithin).and
    (tendsto_snd.eventually (eventually_ge_atTop 0)))).exists
  exact ⟨_, hr, _, hL, fun t ht => ha _ ⟨t, ht, rfl⟩⟩

lemma tube_tracks [ProperSpace E] (hI : IsCompact I) (h : IsPreconnected I)
    (hc : (evo v).Sol c I) (hs : s ∈ I) {δ r L : ℝ}
    (hx : dist x (c s) ≤ δ) (hr : δ ≤ r) (hL : 0 ≤ L)
    (hg : gronwallBound δ L δ (diam I) < r)
    {w : ℝ × E → E}
    (hw : ∀ t ∈ I, ∀ y, dist y (c t) ≤ r → OdeAt w (t, y) ∧
      dist (w (t, y)) (v (t, c t)) ≤ L * dist y (c t) + δ) :
    ∀ t ∈ I, (evo w).Lives s x t ∧ dist ((evo w).flow s x t) (c t) ≤ r := by
  have hδ := dist_nonneg.trans hx
  let d := (evo w).flow s x
  let J := I ∩ (evo w).life s x
  have hw₀ := (hw _ hs _ (hx.trans hr)).1
  have hsJ : s ∈ J := ⟨hs, (good w).lives_refl hw₀⟩
  have hJ : IsPreconnected J := (h.ordConnected.inter
    ((good w).isPreconnected_life _ _).ordConnected).isPreconnected
  have hd : (evo w).Sol d J := ode_mono ((good w).sol_flow s x) inter_subset_right
  have hc' := ode_mono hc (show J ⊆ I from inter_subset_left)
  have h₀ : dist (d s) (c s) ≤ δ := by simpa [d, Evolution.flow_self]
  have ct : ContinuousOn (fun t => dist (d t) (c t)) J :=
    fun t ht => (ode_continuousOn hd t ht).dist (ode_continuousOn hc' t ht)
  have stay : ∀ t ∈ J, dist (d t) (c t) ≤ r := by
    apply Evolution.bootstrap hJ hsJ (fun t => dist (d t) (c t) ≤ r) (h₀.trans hr)
    · intro t ht hb
      have hh := hJ.ordConnected.uIcc_subset hsJ ht
      have est : dist (d t) (c t) ≤ gronwallBound δ L δ |t - s| := by
        rw [dist_eq_norm]
        refine norm_le_gronwall (f := d - c) (f' := fun u => w (u, d u) - v (u, c u)) ?_
          (by rwa [dist_eq_norm] at h₀) ?_
        · exact fun u hu => ((hd _ (hh hu)).2.sub (hc' _ (hh hu)).2).mono hh
        · intro u hu
          simpa [dist_eq_norm] using (hw _ (hh hu).1 _ (hb _ hu)).2
      have lt := (est.trans (gronwallBound_mono hδ hδ hL
        (dist_le_diam_of_mem hI.isBounded ht.1 hs))).trans_lt hg
      exact ct _ ht (Iic_mem_nhds lt)
    · intro t ht hf
      exact isClosed_Iic.mem_of_frequently_of_tendsto
        (hf.mono fun _ he => he _ right_mem_uIcc) (ct t ht)
  have sub : I ⊆ (evo w).life s x :=
    (good w).subset_life_of_isCompact_graph h hs hw₀
      (tube_compact hI (ode_continuousOn hc) r) (fun _ hq => (hw _ hq.1 _ hq.2).1)
      (fun t ht hl => ⟨ht, stay t ⟨ht, hl⟩⟩)
  exact fun t ht => ⟨sub ht, stay _ ⟨ht, sub ht⟩⟩

lemma choose_small {r : ℝ} (hr : 0 < r) (L d : ℝ) :
    ∃ δ > 0, δ ≤ r ∧ gronwallBound δ L δ d < r := by
  have hh : Continuous (fun δ => gronwallBound δ L δ d) := by
    unfold gronwallBound
    split <;> fun_prop
  have : ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≤ r ∧ gronwallBound δ L δ d < r :=
    (show ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≤ r from Iic_mem_nhds hr).and
      ((hh.tendsto 0).eventually (gt_mem_nhds (by rwa [gronwallBound_ε0_δ0])))
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h.and (this.filter_mono nhdsWithin_le_nhds)).exists

def Approximates (v : ℝ × E → E) (w : ℕ → ℝ × E → E) (q : ℝ × E) : Prop :=
  OdeAt v q ∧
  Tendsto (fun z => w z.1 z.2) (atTop ×ˢ 𝓝 q) (𝓝 (v q)) ∧
  ∀ᶠ z in atTop ×ˢ 𝓝 q, OdeAt (w z.1) z.2

variable {w : ℕ → ℝ × E → E} [ProperSpace E] {a : ℕ → ℝ} {b : ℕ → E}

lemma tracks (hI : IsCompact I) (h : IsPreconnected I)
    (hc : (evo v).Sol c I)
    (hw : ∀ t ∈ I, ∀ᶠ q in 𝓝 (t, c t), Approximates v w q)
    (ha : ∀ᶠ i in atTop, a i ∈ I) (hb : Tendsto (fun i => dist (b i) (c (a i))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ I, (evo (w i)).Lives (a i) (b i) t ∧
        dist ((evo (w i)).flow (a i) (b i) t) (c t) ≤ ε := by
  have hc' := ode_continuousOn hc
  obtain ⟨r, hr, L, hL, lip⟩ := tube_lip hI hc' (fun _ ht => (hc _ ht).1) hw
  obtain ⟨δ, hδ, hs, hg⟩ := choose_small (lt_min hr he) L (diam I)
  have err : ∀ᶠ i in atTop, ∀ q ∈ tube I c r, OdeAt (w i) q ∧ dist (w i q) (v q) ≤ δ := by
    refine spread (tube_compact hI hc' _) ?_
    intro q hq
    obtain ⟨⟨A, hA, hv, -⟩, ht, ho⟩ := (lip _ hq.1 _ hq.2).1
    exact ho.and ((ht.dist ((hv.continuousAt hA).tendsto.comp tendsto_snd))
      (Iic_mem_nhds (by rwa [dist_self])))
  filter_upwards [ha, hb.eventually (ge_mem_nhds hδ), err] with i hi hb err
  have tr := tube_tracks hI h hc hi hb hs hL hg (w := w i) (by
    intro t ht y hy
    replace hy := le_trans hy (min_le_left _ _)
    obtain ⟨ho, he⟩ := err (t, y) ⟨ht, hy⟩
    refine ⟨ho, (dist_triangle _ (v (t, y)) _).trans ?_⟩
    rw [add_comm]
    exact add_le_add (lip t ht y hy).2 he)
  exact fun t ht => ⟨(tr t ht).1, (tr t ht).2.trans (min_le_right _ _)⟩

lemma enlarge {s t : ℝ} (hst : s ≤ t) {P : ℝ → Prop}
    (h : ∀ u ∈ Icc s t, ∀ᶠ z in 𝓝 u, P z) :
    ∃ J : Set ℝ, IsCompact J ∧ IsPreconnected J ∧ (∀ u ∈ Icc s t, J ∈ 𝓝 u) ∧
      ∀ u ∈ J, P u := by
  obtain ⟨a, b, hs, ha, h₁⟩ := exists_Icc_mem_subset_of_mem_nhds (h s ⟨le_rfl, hst⟩)
  obtain ⟨c, d, ht, hd, h₂⟩ := exists_Icc_mem_subset_of_mem_nhds (h t ⟨hst, le_rfl⟩)
  refine ⟨Icc a d, isCompact_Icc, isPreconnected_Icc, fun u hu =>
    Icc_mem_nhds ((Icc_mem_nhds_iff.mp ha).1.trans_le hu.1)
      (hu.2.trans_lt (Icc_mem_nhds_iff.mp hd).2), ?_⟩
  intro u hu
  rcases le_total u s with he | he
  · exact h₁ ⟨hu.1, he.trans hs.2⟩
  rcases le_total u t with he' | he'
  · exact (h _ ⟨he, he'⟩).self_of_nhds
  · exact h₂ ⟨ht.1.trans he', hu.2⟩

/-- Solve along a given reference trajectory, with varying launch time.
Assumes convergence of the RHS near the trajectory but does *not*
require uniform Lipschitz bounds on approximating fields. -/
lemma solve {t : ℝ} (hst : s ≤ t)
    (hc : ∀ u ∈ Icc s t, HasDerivWithinAt c (v (u, c u)) (Icc s t) u)
    (hw : ∀ u ∈ Icc s t, ∀ᶠ q in 𝓝 (u, c u), Approximates v w q)
    (ha : Tendsto a atTop (𝓝 s)) (hb : Tendsto b atTop (𝓝 (c s))) :
    ∃ d : ℕ → ℝ → E, (∀ i, d i (a i) = b i) ∧ ∀ u ∈ Icc s t,
      Tendsto (fun z => d z.1 z.2) (atTop ×ˢ 𝓝 u) (𝓝 (c u)) ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 u, HasDerivAt (d z.1) (w z.1 (z.2, d z.1 z.2)) z.2 := by
  have sol : (evo v).Sol c (Icc s t) :=
    fun u hu => ⟨(hw u hu).self_of_nhds.1, hc u hu⟩
  let f := (evo v).flow s (c s)
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have fe : EqOn f c (Icc s t) := fun _ hu =>
    (good v).eq_of_sol isPreconnected_Icc sol hs hu
  have near : ∀ u ∈ Icc s t, ∀ᶠ z in 𝓝 u, (evo v).Lives s (c s) z ∧
      ∀ᶠ q in 𝓝 (z, f z), Approximates v w q := by
    intro u hu
    have hl := (good v).lives_of_sol isPreconnected_Icc sol hs hu
    specialize hw u hu
    rw [← fe hu] at hw
    exact Eventually.and (((good v).isOpen_life _ _).mem_nhds hl)
      ((tendsto_id.prodMk_nhds ((good v).continuousAt_flow hl)).eventually hw.eventually_nhds)
  obtain ⟨J, hJ, hJ', hmem, jl⟩ := enlarge hst near
  have fj : (evo v).Sol f J := ode_mono ((good v).sol_flow _ _) fun _ hj => (jl _ hj).1
  have ct : ∀ u ∈ Icc s t, Tendsto f (𝓝 u) (𝓝 (c u)) := fun u hu => by
    rw [← fe hu]
    exact (ode_continuousOn fj).continuousAt (hmem _ hu)
  have hdist := hb.dist ((ct s hs).comp ha)
  rw [dist_self] at hdist
  refine ⟨fun i => (evo (w i)).flow (a i) (b i), fun i => Evolution.flow_self .., ?_⟩
  intro u hu
  have ev (ε : ℝ) (he : 0 < ε) : ∀ᶠ z in atTop ×ˢ 𝓝 u,
      (evo (w z.1)).Lives (a z.1) (b z.1) z.2 ∧
      dist ((evo (w z.1)).flow (a z.1) (b z.1) z.2) (f z.2) ≤ ε := by
    have tr := tracks hJ hJ' fj (fun _ hj => (jl _ hj).2) (ha (hmem _ hs)) hdist he
    filter_upwards [tr.prod_inl _, tendsto_snd (hmem _ hu)] with z h₁ h₂ using h₁ _ h₂
  constructor
  · apply ((ct u hu).comp tendsto_snd).congr_dist
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [ev _ (half_pos he)] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact hz.2.trans_lt (half_lt_self he)
  · exact (ev 1 one_pos).mono fun z hz => Evolution.Good.hasDerivAt (good _) hz.1

end Control

end

open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Intrinsic drives and uniqueness -/

section
abbrev State (M : Mfd 4) := M × Mat 4 4
abbrev FlatState := V 4 × Mat 4 4

def push (M N : Mfd 4) (f : M → N) (p : State M) : State N :=
  (f p.1, jac M N f p.1 * p.2)

structure Helm where
  signal : ℝ → V 4
  ct : Continuous signal

section
variable {M N : Mfd 4} {U : Set M} {W : Set N} {g : Lor M} {k : Lor N}
  {v : Helm} {c d : ℝ → State M} {I J : Set ℝ} {f : M → N}

def Drives (g : Lor M) (U : Set M) (v : Helm) (c : ℝ → State M) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, (c t).1 ∈ U ∧ ∀ j,
    M.HasCovWithinAt g.mat (fun t => (c t).1) (fun t => (c t).2.col j)
      ((c t).2 *ᵥ v.signal t) 0 I t

def Port (g : Lor M) (k : Lor N) (W : Set N) (f : M → N) (x : M) : Prop :=
  ∃ U, x ∈ U ∧ g.LocalIso k 1 U W f

lemma Port.mem {x} (h : Port g k W f x) : f x ∈ W := by
  obtain ⟨_, hx, he⟩ := h
  exact he.mapsTo hx

lemma Drives.mono (hc : Drives g U v c I) (hj : J ⊆ I) : Drives g U v c J :=
  fun _ ht => ⟨(hc _ (hj ht)).1, fun j => ((hc _ (hj ht)).2 j).mono hj⟩

lemma Drives.cont (hc : Drives g U v c I) :
    ContinuousOn (fun t => (c t).1) I :=
  fun _ ht => ((hc _ ht).2 0).hasVel.continuousWithinAt

variable [ConnectAPI]

lemma Drives.map (hc : Drives g U v c I)
    (hf : ∀ t ∈ I, Port g k W f (c t).1) (hk : k.Regular 1 W) :
    Drives k W v (fun t => push M N f (c t)) I := by
  intro t ht
  obtain ⟨_, hx, he⟩ := hf t ht
  refine ⟨he.mapsTo hx, fun j => ?_⟩
  have h := ((hc _ ht).2 j).map (he.cdAt hx) (he.det _ hx)
    (hk.isMetricAt (he.mapsTo hx)) (he.eventuallyEq_mat hx).symm
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h
  exact h

lemma Drives.congr (hc : Drives g U v c I) (h : EqOn d c I) : Drives g U v d I := by
  intro t ht
  rw [h ht]
  refine ⟨(hc t ht).1, fun j => ((hc t ht).2 j).congr ?_ ?_ ht⟩
  · exact fun _ hx => congrArg Prod.fst (h hx)
  · exact fun _ hx => congrArg (fun p => p.2.col j) (h hx)

lemma Drives.union (hI : Drives g U v c I) (hJ : Drives g U v c J)
    (hi : IsClosed I) (hj : IsClosed J) : Drives g U v c (I ∪ J) := by
  intro t ht
  refine ⟨ht.elim (fun e => (hI _ e).1) (fun e => (hJ _ e).1), fun j => ?_⟩
  by_cases h : t ∈ I
  · by_cases k : t ∈ J
    · have a := (hI _ h).2 j
      have b := (hJ _ k).2 j
      exact ⟨a.hasVel.union b.hasVel, a.hasDeriv.union b.hasDeriv⟩
    refine ((hI _ h).2 j).mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (hj.isOpen_compl.mem_nhds k),
      self_mem_nhdsWithin] with s hs h' using h'.resolve_right hs
  refine ((hJ _ (ht.resolve_left h)).2 j).mono_of_mem_nhdsWithin ?_
  filter_upwards [nhdsWithin_le_nhds (hi.isOpen_compl.mem_nhds h),
    self_mem_nhdsWithin] with s hs h' using h'.resolve_left hs

lemma Drives.splice {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e)
    (hc : Drives g U v c (Icc a b)) (hd : Drives g U v d (Icc b e)) (he : c b = d b) :
    ∃ z, Drives g U v z (Icc a e) ∧ z a = c a ∧ z e = d e := by
  let z t := if t ≤ b then c t else d t
  have h₁ : EqOn z c (Icc a b) := fun t ht => ite_eq_left ht.2
  have h₂ : EqOn z d (Icc b e) := by
    intro t ht
    dsimp only [z]
    split
    · rename_i h
      rwa [h.antisymm ht.1]
    · rfl
  exact ⟨z, ((hc.congr h₁).union (hd.congr h₂) isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc, h₁ ⟨le_rfl, hab⟩, h₂ ⟨hbe, le_rfl⟩⟩

end

open SmoothBranching.Coord

abbrev M4 := V 4 → Mat 4 4

def rate (Γ : T3 4) (u : V 4) (F : Mat 4 4) : FlatState :=
  let w := F *ᵥ u
  (w, Matrix.of fun i j => (0 : V 4) i -
    ∑ k, ∑ l, Γ i k l * w k * F l j)

def rhs (m : M4) (r : V 4 → V 4) (v : Helm)
    (q : ℝ × FlatState) : FlatState :=
  rate (christ m (r q.2.1)) (v.signal q.1) q.2.2

lemma cd_rate : ContDiff ℝ 1 (fun q : T3 4 × V 4 × Mat 4 4 => rate q.1 q.2.1 q.2.2) := by
  have h₁ : ContDiff ℝ 1 (fun q : T3 4 × V 4 × Mat 4 4 => q.1) := contDiff_fst
  have h₂ : ContDiff ℝ 1 (fun q : T3 4 × V 4 × Mat 4 4 => q.2.2) := contDiff_snd.snd
  have hw := h₂.matrix_mulVec contDiff_snd.fst
  refine hw.prodMk (contDiff_matrix.mpr fun i j => ?_)
  simp only [Matrix.of_apply]
  refine contDiff_const.sub (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_)
  have hg := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp h₁ i) k) l
  exact (hg.mul (contDiff_pi.mp hw k)).mul (h₂.matrix_elem l j)

section
variable {c : ℝ → FlatState} {d : FlatState} {I : Set ℝ} {t : ℝ}

lemma deriv_pair : HasDerivWithinAt c d I t ↔
    HasDerivWithinAt (fun t => (c t).1) d.1 I t ∧
    HasDerivWithinAt (fun t => (c t).2) d.2 I t :=
  ⟨fun h => ⟨HasFDerivWithinAt.fst h, HasFDerivWithinAt.snd h⟩,
    fun h => h.1.prodMk h.2⟩

lemma deriv_columns {F : ℝ → Mat 4 4} {A : Mat 4 4} :
    HasDerivWithinAt F A I t ↔ ∀ j, HasDerivWithinAt (fun t => (F t).col j) (A.col j) I t := by
  change HasDerivWithinAt (fun t i j => F t i j) (fun i j => A i j) I t ↔
    ∀ j, HasDerivWithinAt (fun t i => F t i j) (fun i => A i j) I t
  simp only [hasDerivWithinAt_pi]
  exact forall_comm

lemma rhs_iff [ConnectAPI] {m : M4} {v : Helm} :
    HasDerivWithinAt c (rhs m id v (t, c t)) I t ↔
    ∀ j, (flat 4).HasCovWithinAt m (fun t => (c t).1) (fun t => (c t).2.col j)
      ((c t).2 *ᵥ v.signal t) 0 I t := by
  simp only [deriv_pair, deriv_columns, Mfd.hasCov_flat_iff, forall_and, forall_const]
  rfl

end

/-- Ambient metric regularity for driving; without time orientation. -/
def Sound (m : M4) (x : V 4) : Prop :=
  (m x).det ≠ 0 ∧ ContDiffAt ℝ 2 m x

lemma Sound.christ {m : M4} {x : V 4} (h : Sound m x) :
    ContDiffAt ℝ 1 (christ m) x := by
  have hj := CurvatureFn.cd_j1 (k := 1) h.2
  exact (CurvatureFn.cd_christ (r := CurvatureFn.j1 m x) h.1).comp _ hj

lemma subst_ode {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {B : ℝ × E → F} {G : F → E} {a : ℝ × E}
    (ct : Continuous B) (lip : ∀ t, LipschitzWith 1 (fun x => B (t, x)))
    (cd : ContDiffAt ℝ 1 G (B a)) : OdeAt (G ∘ B) a := by
  obtain ⟨K, U, hU, hL⟩ := cd.exists_lipschitzOnWith
  exact ⟨B ⁻¹' U, (ct.tendsto a) hU, hL.continuousOn.comp ct.continuousOn (fun _ => id),
    _, fun t => hL.comp (lip t).lipschitzOnWith (fun _ => id)⟩

lemma rhs_ode {m : M4} {r : V 4 → V 4} {a : ℝ × FlatState}
    (hr : LipschitzWith 1 r) (h : Sound m (r a.2.1)) (v : Helm) :
    OdeAt (rhs m r v) a := by
  let B (q : ℝ × FlatState) := (r q.2.1, v.signal q.1, q.2.2)
  let G (q : V 4 × FlatState) := rate (christ m q.1) q.2.1 q.2.2
  have ct : Continuous B :=
    (hr.continuous.comp continuous_snd.fst).prodMk
      ((v.ct.comp continuous_fst).prodMk continuous_snd.snd)
  have lip (t : ℝ) : LipschitzWith 1 (fun x => B (t, x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [B, Prod.dist_eq] using (max_le_max (hr.dist_le_mul x.1 y.1)
      (show dist x.2 y.2 ≤ _ from le_rfl))
  let D (q : V 4 × FlatState) := (christ m q.1, q.2)
  have hf : ContDiffAt ℝ 1 (christ m) (Prod.fst (B a)) := h.christ
  have hd : ContDiffAt ℝ 1 D (B a) :=
    (hf.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have cd := cd_rate.contDiffAt (x := D (B a)) |>.comp _ hd
  change ContDiffAt ℝ 1 G (B a) at cd
  change OdeAt (G ∘ B) a
  exact subst_ode ct lip cd

lemma sound_of_metric {m : M4} {x} (h : IsMetricAt 2 m x) : Sound m x :=
  ⟨h.det_ne, h.contDiffAt⟩

lemma push_inj {M N : Mfd 4} {g : Lor M} {k : Lor N} {f : M → N} {U W o}
    (he : g.IsoEmb k o U W f) {p q : State M} (hp : p.1 ∈ U) (hq : q.1 ∈ U)
    (h : push M N f p = push M N f q) : p = q := by
  unfold push at h
  obtain ⟨a, b⟩ := Prod.mk.inj h
  have e := he.injOn hp hq a
  rw [e] at b
  exact Prod.ext e (((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (he.det _ hq))).mul_right_inj.mp b)

section
variable [ConnectAPI] {v : Helm} {I : Set ℝ}

lemma Drives.ode {g : Lor (flat 4)} {U} {c : ℝ → FlatState}
    (hg : g.Regular 2 U) (hc : Drives g U v c I) :
    (Control.evo (rhs g.mat id v)).Sol c I :=
  fun t ht =>
    ⟨rhs_ode (a := (t, c t)) LipschitzWith.id
      (sound_of_metric (hg.isMetricAt_flat (hc _ ht).1)) _,
      rhs_iff.mpr (hc _ ht).2⟩

variable {M : Mfd 4} {g : Lor M} {U : Set M} {c d : ℝ → State M} {s : ℝ}

lemma Drives.unique_chart (hg : g.Regular 2 U) (hI : IsPreconnected I)
    {e : OpenPartialHomeomorph M (V 4)} (he : IsChart M (2 + 1) e) (hsu : e.source ⊆ U)
    (hc : Drives g U v c I) (hd : Drives g U v d I)
    (hm : ∀ t ∈ I, (c t).1 ∈ e.source ∧ (d t).1 ∈ e.source)
    (hs : s ∈ I) (eq : c s = d s) : EqOn c d I := by
  have hiso := g.isoEmb_chart he
  have hk := hg.inChart he hsu
  have hf := hiso.toLocalIso.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have hc' := hc.map (fun t ht => ⟨_, (hm t ht).1, hf⟩) (hk.of_le (by decide))
  have hd' := hd.map (fun t ht => ⟨_, (hm t ht).2, hf⟩) (hk.of_le (by decide))
  intro t ht
  exact push_inj hiso (hm _ ht).1 (hm _ ht).2
    ((Control.good _).unique hI (hc'.ode hk) (hd'.ode hk) hs (congrArg _ eq) ht)

lemma Drives.unique (hg : g.Regular 2 U) (hI : IsPreconnected I)
    (hc : Drives g U v c I) (hd : Drives g U v d I)
    (hs : s ∈ I) (eq : c s = d s) : EqOn c d I := by
  intro t ht
  refine (hI.induction₂ (fun x y => c x = d x ↔ c y = d y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hs ht).mp eq
  intro x hx
  by_cases p : (c x).1 = (d x).1
  · obtain ⟨e, hxc, hsu, -, he, -⟩ := hg.exists_flatChart (hc x hx).1
    have hxd : (d x).1 ∈ e.source := p ▸ hxc
    have ev : ∀ᶠ y in 𝓝[I] x, (c y).1 ∈ e.source ∧ (d y).1 ∈ e.source :=
      inter_mem (hc.cont _ hx (e.open_source.mem_nhds hxc))
        (hd.cont _ hx (e.open_source.mem_nhds hxd))
    filter_upwards [self_mem_nhdsWithin,
      tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc continuousWithinAt_id) _
        (eventually_nhdsWithin_iff.mp ev)] with y hy h
    have sub := hI.ordConnected.uIcc_subset hx hy
    have hh {z} := Drives.unique_chart (s := z) hg isPreconnected_uIcc he hsu
      (hc.mono sub) (hd.mono sub) (fun _ hz => h hz (sub hz))
    exact ⟨fun he => hh left_mem_uIcc he right_mem_uIcc,
      fun he => hh right_mem_uIcc he left_mem_uIcc⟩
  · have ev : ∀ᶠ y in 𝓝[I] x, (c y).1 ≠ (d y).1 :=
      (hc.cont x hx).prodMk_nhds (hd.cont x hx)
        (isClosed_diagonal.isOpen_compl.mem_nhds p)
    exact ev.mono fun _ h => iff_of_false
      (fun e => p (congrArg _ e)) (fun e => h (congrArg _ e))

end

/-- A flat drive written in the chosen coordinates. -/
def Trace (m : M4) (v : Helm) (c : ℝ → FlatState) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivWithinAt c (rhs m id v (t, c t)) I t

lemma Trace.congr {m : M4} {v w : Helm} {c I} (hc : Trace m v c I)
    (he : EqOn w.signal v.signal I) : Trace m w c I := by
  intro t ht
  simpa only [rhs, he ht] using hc t ht

lemma trace_drives [ConnectAPI] {g : Lor (flat 4)} {v : Helm} {c I} :
    Trace g.mat v c I ↔ Drives g univ v c I :=
  ⟨fun hc _ ht => ⟨trivial, rhs_iff.mp (hc _ ht)⟩,
   fun hc _ ht => rhs_iff.mpr (hc _ ht).2⟩

lemma helm_extend {s t : ℝ} (hst : s ≤ t) {u : ℝ → V 4}
    (hu : ContinuousOn u (Icc s t)) : ∃ v : Helm, EqOn v.signal u (Icc s t) :=
  ⟨⟨IccExtend hst _, hu.domRestrict.comp continuous_projIcc⟩, fun _ hx =>
    IccExtend_of_mem hst ((Icc s t).domRestrict u) hx⟩

lemma helm_join {v w : Helm} {t : ℝ} (he : v.signal t = w.signal t) :
    ∃ z : Helm, EqOn z.signal v.signal (Iic t) ∧ EqOn z.signal w.signal (Ici t) := by
  have ct : Continuous (fun x => if x ≤ t then v.signal x else w.signal x) :=
    continuous_if_le continuous_id continuous_const v.ct.continuousOn w.ct.continuousOn
      (by rintro _ rfl; exact he)
  refine ⟨⟨_, ct⟩, fun _ hx => ite_eq_left hx, fun x hx => ?_⟩
  dsimp
  split
  · rename_i h
    rwa [h.antisymm hx]
  · rfl

lemma follow [ConnectAPI] [ParallelAPI] {m : M4} {s t : ℝ} (hst : s < t) {c : ℝ → V 4}
    (hc : ContDiff ℝ 1 c) (hm : ∀ x ∈ Icc s t, (flat 4).IsMetricAt 1 m (c x))
    {A : Mat 4 4} (hA : A.det ≠ 0) :
    ∃ (v : Helm) (F : ℝ → Mat 4 4), F s = A ∧ Trace m v (fun x => (c x, F x)) (Icc s t) ∧
      ∀ x ∈ Icc s t, (F x).det ≠ 0 ∧ F x *ᵥ v.signal x = deriv c x := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hst.le⟩
  have cd : CdOn line (flat 4) 1 c (Icc s t) := fun x _ =>
    ((cdAt_iff_contDiffAt line (flat 4)).mpr (hc.contDiffAt (x := x))).cdWithinAt
  choose f hf fs using fun j =>
    Mfd.exists_parallel reg_flat hm cd isPreconnected_Icc hs (A.col j)
  let F (x : ℝ) := Matrix.of fun i j => f j x i
  have h₀ : F s = A := by
    ext i j
    exact congrFun (fs j) i
  have hdet (x) (hx : x ∈ Icc s t) : (F x).det ≠ 0 := by
    have e : pull (m (c x)) (F x) = pull (m (c s)) (F s) := by
      ext i j
      rw [pull_apply, pull_apply]
      exact (hf i).bil_eq (hf j) hm isPreconnected_Icc hx hs
    have : (pull (m (c x)) (F x)).det ≠ 0 := by
      rw [e, h₀]
      exact pull_det_ne (hm _ hs).det_ne hA
    exact (pull_det_ne_iff.mp this).2
  have ct : ContinuousOn F (Icc s t) := by
    refine continuousOn_matrix.mpr fun i j => (continuousOn_pi (f := f j)).mp ?_ i
    intro x hx
    obtain ⟨_, hp⟩ := hf j x hx
    exact (Mfd.hasCov_flat_iff.mp hp).2.continuousWithinAt
  obtain ⟨v, hv⟩ := helm_extend hst.le ((ct.matrix_inv hdet).matrix_mulVec
    (hc.continuous_deriv le_rfl).continuousOn)
  have he (x) (hx : x ∈ Icc s t) : F x *ᵥ v.signal x = deriv c x := by
    rw [hv hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hdet _ hx)), Matrix.one_mulVec]
  refine ⟨v, F, h₀, ?_, fun x hx => ⟨hdet _ hx, he x hx⟩⟩
  intro x hx
  refine rhs_iff.mpr fun j => ?_
  obtain ⟨u, hp⟩ := hf j x hx
  have hu := uniqueDiffOn_Icc hst x hx
  dsimp
  rw [he x hx, ← (hc.differentiable (by decide) x).hasDerivAt.hasDerivWithinAt.derivWithin hu,
    (Mfd.hasCov_flat_iff.mp hp).1.derivWithin hu]
  exact hp

end

/-! ## Replay in charts, including one-sided walls -/

section
abbrev Charts (X : ℕ → Mission) := ∀ i, V 4 → (X i).M

def Harbor (X : Mission) (f : V 4 → X.M) (rev : Bool) (m : M4) (x : V 4) : Prop :=
  Clear m x ∧ Port (lor rev m) X.g X.U f x

/-- Chart information common to uses with and without a gate. -/
structure Glass (S : Set (V 4)) (m : M4) (rev : Bool)
    (X : ℕ → Mission) (f : Charts X) (b : ℕ → M4) : Prop where
  clear : ∀ x ∈ S, Clear m x
  valid : ∀ᶠ i in atTop, (X i).Valid
  val : ∀ x ∈ S, Tendsto (fun q => b q.1 q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (m x))
  der : ∀ x ∈ S, Tendsto (fun q => fderiv ℝ (b q.1) q.2)
    (atTop ×ˢ 𝓝[S] x) (𝓝 (fderiv ℝ m x))
  harbor : ∀ x ∈ S, ∀ᶠ q in atTop ×ˢ 𝓝[S] x, Harbor (X q.1) (f q.1) rev (b q.1) q.2

structure Wall (S : Set (V 4)) (r : V 4 → V 4) : Prop where
  lip : LipschitzWith 1 r
  eq : ∀ x ∈ S, r x = x
  mem : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, r y ∈ S

lemma Wall.all : Wall univ id :=
  ⟨LipschitzWith.id, fun _ _ => rfl, fun _ _ => Eventually.of_forall fun _ => trivial⟩

variable {S : Set (V 4)} {m : M4} {rev : Bool} {X : ℕ → Mission}
  {f : Charts X} {b : ℕ → M4} {r : V 4 → V 4}

lemma Reads.glass (h : Reads m S rev X f)
    (hc : ∀ x ∈ S, Clear m x) (hv : ∀ᶠ i in atTop, (X i).Valid) :
    ∃ b, Glass S m rev X f b := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, hc, hv, fun _ hx => (hb _ hx).1, fun _ hx => (hb _ hx).2.1,
    fun _ hx => (hb _ hx).2.2⟩

lemma lor_mat : (lor rev m).mat = m := by cases rev <;> rfl

lemma Clear.sound {x} (h : Clear m x) : Sound m x :=
  ⟨h.1.det_ne, h.2⟩

open SmoothBranching.Coord

lemma Glass.christ (h : Glass S m rev X f b) {x} (hx : x ∈ S) :
    Tendsto (fun q => christ (b q.1) q.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (christ m x)) := by
  have hj : Tendsto (fun q => CurvatureFn.j1 (b q.1) q.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (CurvatureFn.j1 m x)) :=
    (h.val _ hx).prodMk_nhds (tendsto_pi_nhds.mpr fun i => by
      have := ((ContinuousLinearMap.apply ℝ (Mat 4 4) (Pi.single i 1 : V 4)).continuous.tendsto
        (fderiv ℝ m x)).comp (h.der x hx)
      exact this)
  have cd := CurvatureFn.cd_christ (r := CurvatureFn.j1 m x) (k := 1)
    (h.clear _ hx).sound.1
  have := cd.continuousAt.tendsto.comp hj
  exact this

lemma Glass.rhs (h : Glass S m rev X f b) (hr : Wall S r) (v : Helm)
    {p : ℝ × FlatState} (hp : p.2.1 ∈ S) : ∀ᶠ q in 𝓝 p,
    Control.Approximates (rhs m r v) (fun i => rhs (b i) r v) q := by
  have ev : ∀ᶠ q in 𝓝 p, r q.2.1 ∈ S :=
    (continuous_snd.fst.tendsto p).eventually (hr.mem _ hp)
  filter_upwards [ev.eventually_nhds] with q hq
  have hx := hq.self_of_nhds
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 q
  have tr : Tendsto (fun y => r y.2.1) (𝓝 q) (𝓝[S] (r q.2.1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hr.lip.continuous.comp continuous_snd.fst).tendsto q, hq⟩
  have te : Tendsto (fun z => (z.1, r z.2.2.1)) l (atTop ×ˢ 𝓝[S] (r q.2.1)) :=
    tendsto_fst.prodMk (tr.comp tendsto_snd)
  refine ⟨rhs_ode hr.lip (h.clear _ hx).sound v, ?_, ?_⟩
  · have sig : Tendsto (fun z => v.signal z.2.1) l (𝓝 (v.signal q.1)) :=
      ((v.ct.comp continuous_fst).tendsto q).comp tendsto_snd
    have a := ((h.christ hx).comp te).prodMk_nhds
      (sig.prodMk_nhds ((continuous_snd.snd.tendsto q).comp tendsto_snd))
    have := (cd_rate.continuous.tendsto _).comp a
    exact this
  · exact (te.eventually (h.harbor _ hx)).mono fun _ hz => rhs_ode hr.lip hz.1.sound v

def launch (X : Mission) (f : V 4 → X.M) : FlatState → State X.M :=
  push (flat 4) X.M f

def height (y : FlatState) := y.1 0

def pitch (v : Helm) (t : ℝ) (y : FlatState) := (y.2 *ᵥ v.signal t) 0

lemma continuous_height : Continuous height :=
  (continuous_apply _).comp continuous_fst

lemma continuous_pitch (v : Helm) : Continuous (fun z : ℝ × FlatState => pitch v z.1 z.2) :=
  (continuous_apply _).comp (continuous_snd.snd.matrix_mulVec (v.ct.comp continuous_fst))

structure Shadow (v : Helm) (s t : ℝ) (c : ℝ → FlatState)
    (d : ℕ → ℝ → FlatState) : Prop where
  tends : ∀ u ∈ Icc s t,
    Tendsto (fun q => d q.1 q.2) (atTop ×ˢ 𝓝 u) (𝓝 (c u))
  der : ∀ u ∈ Icc s t, ∀ᶠ q in atTop ×ˢ 𝓝 u,
    HasDerivAt (height ∘ d q.1) (pitch v q.2 (d q.1 q.2)) q.2

lemma on_Icc {s t : ℝ} (hst : s ≤ t) {a z : ℕ → ℝ} {P : ℕ → ℝ → Prop}
    (ha : Tendsto a atTop (𝓝 s)) (hz : Tendsto z atTop (𝓝 t))
    (h : ∀ u ∈ Icc s t, ∀ᶠ q in atTop ×ˢ 𝓝 u, P q.1 q.2) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc (a i) (z i), P i u := by
  rw [← uIcc_of_le hst] at h
  exact (Evolution.eventually_uIcc ha hz h).mono fun _ hi u hu =>
    hi u (Icc_subset_uIcc hu)

variable {s t : ℝ} {a : ℕ → ℝ} {v : Helm} {c : ℝ → FlatState}

lemma Glass.replay [ConnectAPI] (h : Glass S m rev X f b) (hr : Wall S r)
    (hst : s ≤ t) (hc : Trace m v c (Icc s t)) (hm : ∀ u ∈ Icc s t, (c u).1 ∈ S)
    {y : ℕ → FlatState} (ha : Tendsto a atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 (c s))) :
    ∃ d : ℕ → ℝ → FlatState, (∀ i, d i (a i) = y i) ∧ Shadow v s t c d ∧
      ∀ (z : ℕ → ℝ), Tendsto z atTop (𝓝 t) →
        (∀ᶠ i in atTop, ∀ u ∈ Icc (a i) (z i), r (d i u).1 = (d i u).1) →
        ∀ᶠ i in atTop, Drives (X i).g (X i).U v (launch (X i) (f i) ∘ d i)
          (Icc (a i) (z i)) := by
  obtain ⟨d, init, hd⟩ := Control.solve hst
    (by
      intro u hu
      simpa only [Alignment.rhs, hr.eq _ (hm u hu)] using! hc u hu)
    (fun u hu => h.rhs hr v (p := (u, c u)) (hm u hu)) ha hy
  refine ⟨d, init, ⟨fun _ hu => (hd _ hu).1, ?_⟩, ?_⟩
  · intro u hu
    filter_upwards [(hd u hu).2] with q hq
    exact hasDerivAt_pi.mp (show HasDerivAt (fun x => (d q.1 x).1) _ _ from
      HasFDerivAt.fst hq) 0
  intro z hz hfix
  have ev : ∀ᶠ i in atTop, ∀ u ∈ Icc (a i) (z i),
      HasDerivAt (d i) (Alignment.rhs (b i) r v (u, d i u)) u ∧
      Harbor (X i) (f i) rev (b i) (r (d i u).1) := by
    refine on_Icc hst ha hz ?_
    intro u hu
    have tr : Tendsto (fun q => r (d q.1 q.2).1) (atTop ×ˢ 𝓝 u) (𝓝[S] (c u).1) := by
      have tt := (continuous_fst.tendsto _).comp (hd _ hu).1
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, tt.eventually (hr.mem _ (hm _ hu))⟩
      simpa only [hr.eq _ (hm _ hu)] using! (hr.lip.continuous.tendsto _).comp tt
    exact (hd u hu).2.and ((tendsto_fst.prodMk tr).eventually (h.harbor _ (hm u hu)))
  filter_upwards [ev, hfix, h.valid] with i hi he hv
  have hi' : Trace (b i) v (d i) (Icc (a i) (z i)) := by
    intro u hu
    simpa only [Alignment.rhs, he u hu] using!
      (hi u hu).1.hasDerivWithinAt (s := Icc (a i) (z i))
  rw [← lor_mat (rev := rev) (m := b i)] at hi'
  refine (trace_drives.mp hi').map (fun u hu => ?_) (hv.toRegular.of_le (by decide))
  exact he u hu ▸ (hi u hu).2.2

lemma hit_level {f : ℝ → ℝ} (hf : f 0 = 0) (hd : ∀ u ∈ Icc 0 (1 + 2 * |f 1 - 1|),
    DifferentiableAt ℝ f u ∧ 1 / 2 ≤ deriv f u) :
    ∃ z, dist 1 z ≤ 2 * |f 1 - 1| ∧ 0 ≤ z ∧ f z = 1 ∧ ∀ u ∈ Icc 0 z, f u ∈ Icc 0 1 := by
  let a := 1 + 2 * |f 1 - 1|
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ct : ContinuousOn f (Icc 0 a) :=
    fun u hu => (hd u hu).1.continuousAt.continuousWithinAt
  have lip := (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ct
    (fun u hu => (hd u (interior_subset hu)).1.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).2)
  have h₁ : 1 ∈ Icc 0 a := ⟨zero_le_one, ha⟩
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have he := le_abs_self (f 1 - 1)
  have hm := neg_le_abs (f 1 - 1)
  have hb := lip 1 h₁ a ⟨ha', le_rfl⟩ ha
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc ha' ct (show 1 ∈ Icc (f 0) (f a) from
    ⟨by rw [hf]; norm_num, by dsimp only [a] at *; linarith⟩)
  refine ⟨z, ?_, hz.1, heq, ?_⟩
  · rw [Real.dist_eq, abs_le]
    rcases le_total 1 z with h | h
    · constructor <;> linarith [lip 1 h₁ z hz h]
    · constructor <;> linarith [lip z hz 1 h₁ h]
  intro u hu
  have hu' : u ∈ Icc 0 a := ⟨hu.1, hu.2.trans hz.2⟩
  have := lip 0 ⟨le_rfl, ha'⟩ u hu' hu.1
  constructor <;> linarith [lip u hu' z hz hu.2, hu.1, hu.2]

namespace Shadow
variable {d : ℕ → ℝ → FlatState}

lemma at_time (h : Shadow v s t c d) {u} (hu : u ∈ Icc s t)
    (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun i => d i (a i)) atTop (𝓝 (c u)) :=
  (h.tends u hu).comp (tendsto_id.prodMk ha)

lemma pitch_tends (h : Shadow v s t c d) {u} (hu : u ∈ Icc s t) :
    Tendsto (fun q => pitch v q.2 (d q.1 q.2)) (atTop ×ˢ 𝓝 u) (𝓝 (pitch v u (c u))) :=
  ((continuous_pitch v).tendsto _).comp (tendsto_snd.prodMk_nhds (h.tends _ hu))

lemma ascend (h : Shadow v 0 1 c d)
    (h₁ : height (c 1) = 1) (hp : ∀ u ∈ Icc 0 1, pitch v u (c u) = 1)
    (h₀ : ∀ i, height (d i 0) = 0) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 1) ∧
      ∀ᶠ i in atTop, 0 ≤ z i ∧ height (d i (z i)) = 1 ∧
        ∀ u ∈ Icc 0 (z i), height (d i u) ∈ Icc 0 1 := by
  let F (i) := height ∘ d i
  have te : Tendsto (fun i => F i 1) atTop (𝓝 1) := by
    have hu : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    simpa only [h₁] using! (continuous_height.tendsto _).comp (h.at_time hu tendsto_const_nhds)
  have tr : Tendsto (fun i => 2 * |F i 1 - 1|) atTop (𝓝 0) := by
    simpa using (te.sub_const 1).abs.const_mul 2
  have ta := tr.const_add 1
  rw [add_zero] at ta
  have ev : ∀ᶠ i in atTop, ∀ u ∈ Icc 0 (1 + 2 * |F i 1 - 1|),
      DifferentiableAt ℝ (F i) u ∧ 1 / 2 ≤ deriv (F i) u := by
    apply on_Icc zero_le_one tendsto_const_nhds ta
    intro u hu
    have he : 1 / 2 < pitch v u (c u) := by rw [hp _ hu]; norm_num
    filter_upwards [h.der u hu, h.pitch_tends hu (Ici_mem_nhds he)] with q hq he
    exact ⟨hq.differentiableAt, hq.deriv.symm ▸ he⟩
  obtain ⟨z, hz⟩ := (ev.mono (fun i hi => hit_level (f := F i) (h₀ i) hi)).choice
  exact ⟨z, tendsto_const_nhds.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hz.mono fun _ hi => hi.1) tr), hz.mono fun _ hi => hi.2⟩

lemma descend (h : Shadow v s t c d) (hst : s ≤ t)
    {G : ℝ} (hc : ∀ u ∈ Ioc s t, height (c u) < G)
    (hp : pitch v s (c s) < 0) (ha : Tendsto a atTop (𝓝 s))
    (h₀ : ∀ᶠ i in atTop, height (d i (a i)) = G) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc (a i) t, height (d i u) ≤ G := by
  have hs : s ∈ Icc s t := ⟨le_rfl, hst⟩
  let F i := height ∘ d i
  have ev : ∀ᶠ q in atTop ×ˢ 𝓝 s,
      ContinuousAt (F q.1) q.2 ∧ deriv (F q.1) q.2 < 0 := by
    filter_upwards [h.der _ hs, h.pitch_tends hs (Iio_mem_nhds hp)] with q hq he
    exact ⟨hq.continuousAt, hq.deriv.symm ▸ he⟩
  obtain ⟨U, hU, W, hW, hw⟩ := mem_prod_iff.mp ev
  obtain ⟨x, y, -, hxy, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hW
  have hh : ∀ᶠ i in atTop, ∀ u ∈ Icc (a i) t, u ∈ Icc x y ∨ F i u ≤ G := by
    apply on_Icc hst ha tendsto_const_nhds
    intro u hu
    rcases hu.1.eq_or_lt with rfl | lt
    · filter_upwards [tendsto_snd hxy] with q hq using Or.inl hq
    · filter_upwards [((continuous_height.tendsto _).comp (h.tends _ hu))
        (Iic_mem_nhds (hc _ ⟨lt, hu.2⟩))] with q hq using Or.inr hq
  filter_upwards [hU, hh, h₀, ha hxy] with i hi hh he hx
  have anti : AntitoneOn (F i) (Icc x y) :=
    (strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (@hw (i, u) ⟨hi, hsub hu⟩).1.continuousWithinAt)
      (fun u hu => (@hw (i, u) ⟨hi, hsub (interior_subset hu)⟩).2)).antitoneOn
  exact fun u hu => (hh _ hu).elim (fun h' => (anti hx h' hu.1).trans_eq he) id

end Shadow

end

/-! ## The marking-adapted compass and turn at a gate -/

section
/-- Frame at a marked slice: normal and three tangent columns. -/
def compass (c : Cone 4) (A : Mat 4 3) : Mat 4 4 :=
  prependCol (c.normal A) A

def origin {M : Mfd 4} (g : Lor M) (a : V 3 → M) (z : V 3) : State M :=
  (a z, compass (g.cone (a z)) (jac (flat 3) M a z))

def ProperMark {M : Mfd 4} (g : Lor M) (a : V 3 → M) (z : V 3) : Prop :=
  (pull (g.mat (a z)) (jac (flat 3) M a z)).PosDef

lemma mission_proper {X : Mission} (h : X.Valid) (z : V 3) : ProperMark X.g X.σ z :=
  h.spacelike z

lemma Port.push_origin {M N : Mfd 4} {g : Lor M} {k : Lor N} {W : Set N} {f : M → N}
    {a : V 3 → M} {b : V 3 → N} {z}
    (hp : Port g k W f (a z)) (hk : k.Regular 1 W)
    (hc : CdAt (flat 3) M 1 a z) (he : f ∘ a =ᶠ[𝓝 z] b)
    (hs : ProperMark g a z ∨ ProperMark k b z) :
    ProperMark g a z ∧ push M N f (origin g a z) = origin k b z := by
  obtain ⟨_, hx, hf⟩ := hp
  have ej : jac (flat 3) N b z = jac M N f (a z) * jac (flat 3) M a z :=
    (jac_congr he.symm).trans (jac_comp _ (hf.cdAt_one hx) hc)
  have ee : b z = f (a z) := he.self_of_nhds.symm
  have hiff : ProperMark k b z ↔ ProperMark g a z := by
    unfold ProperMark
    rw [ej, ee, pull_mul, hf.mat hx]
  have hs' := hs.elim id hiff.mp
  refine ⟨hs', ?_⟩
  have pos := hiff.mpr hs'
  unfold ProperMark at pos
  rw [ej, ee] at pos
  dsimp only [origin, push, compass]
  rw [mul_prependCol, ee, ej, ← hf.cone _ hx,
    (hk.good _ (hf.mapsTo hx)).normal_pull (hf.det _ hx) pos]

lemma tendsto_compass {α : Type*} {l : Filter α} {C : α → Cone 4} {c} {A : Mat 4 3}
    (ht : Tendsto C l (𝓝 c)) (hc : c.Good) (ha : (pull c.g A).PosDef) :
    Tendsto (fun i => compass (C i) A) l (𝓝 (compass c A)) :=
  have h : ContDiff ℝ 1 (fun u => prependCol u A) :=
    contDiff_id.prependCol contDiff_const
  (h.continuous.tendsto _).comp (ht.cone_normal tendsto_const_nhds hc ha)

variable {m : M4} {rev : Bool} {x : V 4}

lemma Clear.good (rev : Bool) (h : Clear m x) : ((lor rev m).cone x).Good := by
  cases rev
  · exact h.1.good
  · exact h.1.good.reverse

lemma metricAt (h : ∀ᶠ y in 𝓝 x, Clear m y) :
    (flat 4).IsMetricAt 1 m x :=
  Mfd.isMetricAt_flat_iff.mpr
    ⟨h.self_of_nhds.2.of_le (by decide), h.mono (fun _ hh => hh.1.isSymm),
      h.self_of_nhds.1.det_ne⟩

lemma jac_tx (t : ℝ) (z : V 3) : jac (flat 3) (flat 4) (tx t) z = sliceIncl 3 := by
  rw [jac_flat]
  exact jacmat_tx_eq_sliceIncl _ _

def basis (rev : Bool) (m : M4) (x : V 4) : Mat 4 4 :=
  compass ((lor rev m).cone x) (sliceIncl 3)

lemma origin_tx (rev : Bool) (m : M4) (t : ℝ) (z : V 3) :
    origin (lor rev m) (tx t) z = (tx t z, basis rev m (tx t z)) := by
  rw [origin, jac_tx]; rfl

lemma Clear.pos (rev : Bool) (h : Clear m x) :
    (pull ((lor rev m).cone x).g (sliceIncl 3)).PosDef := by
  cases rev <;> exact h.1.sliceIncl_posDef

lemma Clear.basis_det (h : Clear m x) (rev : Bool) : (basis rev m x).det ≠ 0 :=
  ((h.good rev).normal_isUnitNormal (h.pos rev)).prependCol_det_ne

lemma Harbor.tx_push {X : Mission} {f : V 4 → X.M} {t z}
    (h : Harbor X f rev m (tx t z)) (hv : X.Valid) {a : V 3 → X.M}
    (ha : f ∘ tx t =ᶠ[𝓝 z] a) :
    launch X f (tx t z, basis rev m (tx t z)) = origin X.g a z := by
  rw [← origin_tx]
  refine (h.2.push_origin (hv.toRegular.of_le (by decide)) ?_ ha (.inl ?_)).2
  · exact (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr (contDiff_const.tx contDiff_id).contDiffAt
  · rw [ProperMark, jac_tx]
    exact h.1.pos rev

def turn (m k : M4) (x y : V 4) : Mat 4 4 := basis true k y * (basis false m x)⁻¹

lemma turn_det {k : M4} {y} (h : Clear m x) (h' : Clear k y) :
    (turn m k x y).det ≠ 0 := by
  rw [turn, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (h'.basis_det _) (inv_ne_zero (h.basis_det _))

lemma inward {k : M4} {y} (h : Clear m x) (h' : Clear k y) (u : V 4) (hu : 0 < u 0) :
    (turn m k x y *ᵥ u) 0 < 0 := by
  let v := (basis false m x)⁻¹ *ᵥ u
  have e : basis false m x *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.basis_det _)), Matrix.one_mulVec]
  have hv : 0 < v 0 := by
    change prependCol ((Cone.ofSlice (m x)).normal _) _ *ᵥ v = u at e
    rw [h.1.normal_sliceIncl, prependCol_mulVec, sliceIncl_mulVec] at e
    rw [← e] at hu
    simp [h.1.sliceNormal_zero] at hu
    exact pos_of_mul_pos_left hu (inv_pos.mpr h.1.lapse_pos).le
  rw [turn, ← Matrix.mulVec_mulVec]
  change (prependCol ((Cone.ofSlice (k y)).reverse.normal _) _ *ᵥ v) 0 < 0
  rw [h'.1.good.normal_reverse h'.1.sliceIncl_posDef, h'.1.normal_sliceIncl, prependCol_mulVec,
    sliceIncl_mulVec]
  simpa [h'.1.sliceNormal_zero] using mul_pos hv (inv_pos.mpr h'.1.lapse_pos)

lemma turn_launch {X : Mission} {f g : V 4 → X.M} {s t z} {k : M4}
    (h : Harbor X f false m (tx s z)) (h' : Harbor X g true k (tx t z)) (hv : X.Valid)
    (he : f ∘ tx s =ᶠ[𝓝 z] g ∘ tx t) (A : Mat 4 4) :
    launch X g (tx t z, turn m k (tx s z) (tx t z) * A) = launch X f (tx s z, A) := by
  have e := (h'.tx_push hv (.refl _ _)).trans (h.tx_push hv he).symm
  dsimp only [launch, push] at e ⊢
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rw [e₁, turn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e₂,
    Matrix.mul_assoc _ (basis false m _), Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.1.basis_det _)), Matrix.mul_one]

variable {S : Set (V 4)} {X : ℕ → Mission}
  {f : Charts X} {b : ℕ → M4}

lemma Glass.cone (h : Glass S m rev X f b) (hx : x ∈ S) :
    Tendsto (fun q => (lor rev (b q.1)).cone q.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 ((lor rev m).cone x)) := by
  have hh := (h.val _ hx).cone_ofSlice (h.clear _ hx).1
    ((h.harbor _ hx).mono (fun _ hq => hq.1.1.isSymm))
  cases rev
  · exact hh
  · exact hh.cone_reverse

lemma Glass.basis_at (h : Glass S m rev X f b) (hx : x ∈ S) {y : ℕ → V 4}
    (hy : Tendsto y atTop (𝓝[S] x)) :
    Tendsto (fun i => basis rev (b i) (y i)) atTop (𝓝 (basis rev m x)) :=
  tendsto_compass ((h.cone hx).comp (tendsto_id.prodMk hy)) ((h.clear _ hx).good _)
    ((h.clear _ hx).pos _)

lemma Glass.harbor_at (h : Glass S m rev X f b) (hx : x ∈ S) {y : ℕ → V 4}
    (hy : Tendsto y atTop (𝓝[S] x)) :
    ∀ᶠ i in atTop, Harbor (X i) (f i) rev (b i) (y i) :=
  (tendsto_id.prodMk hy).eventually (h.harbor _ hx)

lemma Glass.origin_at (h : Glass S m rev X f b) {a : V 3 → V 4} {z}
    (hx : a z ∈ S) (hp : ProperMark (lor rev m) a z) :
    Tendsto (fun i => origin (lor rev (b i)) a z) atTop (𝓝 (origin (lor rev m) a z)) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_compass
    ((h.cone hx).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx)))
    ((h.clear _ hx).good _) hp)

end

/-! ## Tests: the chronological future of a drive endpoint -/

section
section
variable {S : Set (V 4)} {m : M4} {rev : Bool} {X : ℕ → Mission}
  {f : Charts X} {b : ℕ → M4}

lemma chron_chord [Lor.PathCalc] {k : M4} {Y : Mission} {e : V 4 → Y.M} {y z} {t : ℝ}
    (ht : 0 < t)
    (h : ∀ u ∈ segment ℝ y z, Harbor Y e rev k u ∧ (lor rev k).time u (t • (z - y))) :
    Y.g.Chron Y.U (e y) (e z) := by
  have hh : (lor rev k).Chron (segment ℝ y z) y z :=
    Lor.Chron.of_segment Subset.rfl fun u hu =>
      (((h u hu).1.1.good rev).time_smul_iff ht).mp (h u hu).2
  refine hh.map (fun u hu => (h _ hu).1.2.mem) ?_ ?_
  · intro u hu
    obtain ⟨_, hx, hi⟩ := (h _ hu).1.2
    exact hi.cdAt_one hx
  · intro u hu v
    obtain ⟨_, hx, hi⟩ := (h _ hu).1.2
    exact (hi.time_iff hx).mpr

lemma Glass.chron [Lor.PathTheory] (h : Glass S m rev X f b)
    {U} (ho : IsOpen U) (hs : U ⊆ S)
    {x y} (hxy : (lor rev m).Chron U x y)
    {w : ℕ → V 4} (hw : Tendsto w atTop (𝓝 x)) :
    ∀ᶠ p in atTop ×ˢ 𝓝 y, (X p.1).g.Chron (X p.1).U (f p.1 (w p.1)) (f p.1 p.2) := by
  obtain ⟨A, hA, B, hB, ev⟩ := hxy.stable_of_local (l := atTop)
    (fun i a b => (X i).g.Chron (X i).U (f i a) (f i b))
    (fun _ _ _ _ => Lor.Chron.trans) (by
      intro u hu v hv
      have near : ∀ᶠ q in (atTop ×ˢ 𝓝[S] u) ×ˢ 𝓝 v,
          Harbor (X q.1.1) (f q.1.1) rev (b q.1.1) q.1.2 ∧
            (lor rev (b q.1.1)).time q.1.2 q.2 :=
        ((h.harbor _ (hs hu)).prod_inl _).and
          (((h.cone (hs hu)).comp tendsto_fst).eventually_time tendsto_snd
            ((h.clear _ (hs hu)).good rev) hv)
      rw [nhdsWithin_eq_nhds.mpr (mem_of_superset (ho.mem_nhds hu) hs)] at near
      obtain ⟨_, hW, D, hD, he⟩ := mem_prod_iff.mp near
      obtain ⟨_, hN, _, hZ, hm⟩ := mem_prod_iff.mp hW
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hZ
      refine ⟨_, nhdsWithin_le_nhds (Metric.ball_mem_nhds u hr), D, hD, ?_⟩
      filter_upwards [hN] with i hi
      intro a ha b' hb' t ht hdir
      refine chron_chord (rev := rev) (k := b i) ht fun u' hu' => ?_
      exact @he ((i, u'), _) ⟨hm ⟨hi, hb ((convex_ball _ _).segment_subset ha hb' hu')⟩, hdir⟩)
  rw [ho.nhdsWithin_eq hxy.left_mem] at hA
  rw [ho.nhdsWithin_eq hxy.right_mem] at hB
  filter_upwards [ev.prod_inl _, tendsto_fst (hw hA), tendsto_snd hB] with p he ha hb
  exact he _ ha _ hb

end

/-- A token tests for existence of a drive from the marking, ending
chronologically before the point. -/
structure Token where
  label : V 3
  helm : Helm
  span : ℝ
  pos : 0 < span

namespace Token

variable {X : Mission} {M : Mfd 4} {g : Lor M} {U : Set M} {a : V 3 → M}

def arrives (p : Token) (g : Lor M) (U : Set M) (a : V 3 → M) (y : M) : Prop :=
  ∃ c, Drives g U p.helm c (Icc 0 p.span) ∧ c 0 = origin g a p.label ∧ (c p.span).1 = y

def warm (p : Token) (g : Lor M) (U : Set M) (a : V 3 → M) (x : M) : Prop :=
  ∃ y, p.arrives g U a y ∧ g.Chron U y x

variable {p : Token}

lemma warm.from_arrives [ConnectAPI] {x y}
    (hx : p.warm X.g X.U X.σ x)
    (hy : p.arrives X.g X.U X.σ y) (h : X.Valid) :
    X.g.Chron X.U y x := by
  obtain ⟨_, ⟨c, hc, h₀, rfl⟩, he⟩ := hx
  obtain ⟨d, hd, h₁, rfl⟩ := hy
  have eq := Drives.unique h.toRegular.two isPreconnected_Icc hc hd ⟨le_rfl, p.pos.le⟩
    (h₀.trans h₁.symm) (show p.span ∈ Icc 0 p.span from ⟨p.pos.le, le_rfl⟩)
  rwa [← eq]

lemma base_warm [ConnectAPI] [Lor.PathCalc] {m e} (h : Base X.toRegion e m)
    (hv : X.Valid) {A : V 3 → V 4} (hA : e ∘ A = X.σ) {x}
    (hx : p.warm X.g X.U X.σ (e x)) :
    p.warm (Lor.ofSlice m) univ A x := by
  let f := Function.invFun e
  have hl : Function.LeftInverse f e := Function.leftInverse_invFun h.inj
  have hm : f ∘ X.σ = A := by ext z; rw [← hA]; simp [hl _]
  have hf : X.g.LocalIso (Lor.ofSlice m) 1 X.U univ f := by
    have he : (Lor.ofSlice m).IsoEmb X.g 1 univ X.U e :=
      ⟨h.iso.of_le (by decide), fun _ _ _ _ he => h.inj he⟩
    have eq : e '' univ = X.U :=
      subset_antisymm he.mapsTo.image_subset (by rw [image_univ]; exact h.surj)
    rw [← eq]
    exact (he.inverse (fun _ _ => hl _)).toLocalIso
  obtain ⟨_, ⟨c, hc, h₀, rfl⟩, ht⟩ := hx
  have hc₀ : X.σ p.label ∈ X.U := by
    have := (hc 0 ⟨le_rfl, p.pos.le⟩).1
    rwa [h₀] at this
  have hp : Port X.g (Lor.ofSlice m) univ f (X.σ p.label) := ⟨_, hc₀, hf⟩
  have hr := h.reg.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
  refine ⟨_, ⟨_, hc.map (fun _ hs => ⟨_, (hc _ hs).1, hf⟩) hr, ?_, rfl⟩, ?_⟩
  · rw [h₀]
    have cd : CdAt (flat 3) X.M 1 X.σ p.label :=
      (hv.cd _ trivial).of_le (by decide)
    exact (hp.push_origin hr cd (Eventually.of_forall (congrFun hm))
      (.inl (mission_proper hv _))).2
  · have he := ht.map hf.mapsTo (fun _ => hf.cdAt_one) (fun _ hs _ => (hf.time_iff hs).mpr)
    rwa [hl x] at he

section
variable {m : M4} {e : V 4 → X.M} {A : V 3 → V 4} {Y : ℕ → Mission} {f : Charts Y} {b : ℕ → M4}

lemma glass (h : Frames X e m Y f b A) : Glass univ m false Y f b := by
  refine ⟨fun x _ => ⟨h.base.sliced x, ?_⟩, h.eventually, ?_, ?_, ?_⟩
  · exact (h.base.reg.isMetricAt_flat (mem_univ x)).contDiffAt.of_le (by decide)
  · intro x _
    rw [nhdsWithin_univ]
    exact (h.tends x).tendsto
  · intro x _
    rw [nhdsWithin_univ]
    exact ((h.tends x).fderiv_right (m := 1) (by decide)).tendsto
  · intro x _
    rw [nhdsWithin_univ]
    obtain ⟨K, hc, hk⟩ := exists_compact_mem_nhds x
    filter_upwards [(h.patch K hc).prod_inl _, tendsto_snd hk,
      (h.tends x).tendsto.eventually (h.base.sliced x).eventually_symm] with
      ⟨i, z⟩ ⟨U, hu, hp⟩ hz hs
    exact ⟨⟨hs (hp.reg.good _ (hu hz)).isSymm,
        (hp.reg.isMetricAt_flat (hu hz)).contDiffAt.of_le (by decide)⟩,
      U, hu hz, hp.iso.of_le (by decide)⟩

lemma stable [ConnectAPI] [Lor.PathTheory] (h : Frames X e m Y f b A) {x}
    (hx : p.warm X.g X.U X.σ (e x)) :
    ∀ᶠ q in atTop ×ˢ 𝓝 x, p.warm (Y q.1).g (Y q.1).U (Y q.1).σ (f q.1 q.2) := by
  obtain ⟨_, ⟨c, hc, he, rfl⟩, ht⟩ := base_warm h.base h.valid h.mark hx
  have cd : CdAt (flat 3) (flat 4) 1 A p.label :=
    (cdAt_iff_contDiffAt (flat 3) (flat 4)).mpr ((h.cd.of_le (by decide)).contDiffAt)
  have hp : ProperMark (lor false m) A p.label := by
    have hi : Port (lor false m) X.g X.U e (A p.label) :=
      ⟨_, mem_univ _, h.base.iso.of_le (by decide)⟩
    exact (hi.push_origin (h.valid.toRegular.of_le (by decide)) cd
      (Eventually.of_forall (congrFun h.mark)) (.inr (mission_proper h.valid _))).1
  have hg := glass h
  have hy : Tendsto (fun i => origin (lor false (b i)) A p.label) atTop (𝓝 (c 0)) := by
    rw [he]
    exact hg.origin_at trivial hp
  have tr := trace_drives.mpr hc
  change Trace m _ _ _ at tr
  obtain ⟨d, he', sh, lift⟩ := hg.replay Wall.all p.pos.le tr
    (fun _ _ => trivial) tendsto_const_nhds hy
  have hy' : Tendsto (fun i => (d i p.span).1) atTop (𝓝 (c p.span).1) :=
    (continuous_fst.tendsto _).comp
      (sh.at_time ⟨p.pos.le, le_rfl⟩ tendsto_const_nhds)
  have arrived : ∀ᶠ i in atTop, p.arrives (Y i).g (Y i).U (Y i).σ (f i (d i p.span).1) := by
    obtain ⟨K, hc, hk⟩ := exists_compact_mem_nhds p.label
    filter_upwards [lift _ tendsto_const_nhds (Eventually.of_forall fun _ _ _ => rfl),
      h.marking K hc, h.eventually,
      hg.harbor_at (mem_univ (A p.label)) (tendsto_const_nhdsWithin trivial)] with
      i hi mk hv hp
    refine ⟨_, hi, ?_, rfl⟩
    rw [Function.comp_apply, he' i]
    exact (hp.2.push_origin (hv.toRegular.of_le (by decide)) cd
      (eventuallyEq_of_mem hk mk) (.inr (mission_proper hv _))).2
  filter_upwards [arrived.prod_inl _, hg.chron isOpen_univ Subset.rfl ht hy'] with q h₁ h₂
  exact ⟨_, h₁, h₂⟩

end

def test [ConnectAPI] [Lor.PathTheory] (T : Set Token) : Test where
  hot X := {x | ∃ p ∈ T, p.warm X.g X.U X.σ x}
  isOpen h := isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨p, hp, y, hy, he⟩
    exact (he.eventually_right h.toGoodOn h.isOpen).mono fun _ h' => ⟨p, hp, y, hy, h'⟩)
  subset _ := by rintro _ ⟨_, _, _, _, he⟩; exact he.right_mem
  stable h _ := by
    rintro ⟨p, hp, he⟩
    exact (stable h he).mono fun _ h' => ⟨p, hp, h'⟩

end Token

end

/-! ## Through the gate -/

section
def Reach (S : Set (V 4)) (x w y : V 4) : Prop :=
  ∃ (c : ℝ → V 4) (b : ℝ), 1 < b ∧ ContDiff ℝ 1 c ∧ c 1 = x ∧ deriv c 1 = w ∧
    (∀ t, 1 < t → c t ∈ S) ∧ ∀ t, b ≤ t → c t = y

section
variable {S : Set (V 4)} {x w y z : V 4}

lemma reach_blend {c : ℝ → V 4} (hc : ContDiff ℝ 1 c) (he : c 1 = x) (hd : deriv c 1 = w)
    {a b : ℝ} (ha : 1 < a) (hb : a < b)
    (hm : ∀ t ∈ Ioc 1 a, c t ∈ S)
    (hs : ∀ t ∈ Icc a b, segment ℝ (c t) y ⊆ S) : Reach S x w y := by
  let r (t : ℝ) := Real.smoothTransition ((t - a) / (b - a))
  let f t := (1 - r t) • c t + r t • y
  have hab := sub_pos.mpr hb
  have fl (t) (ht : t ≤ a) : f t = c t := by
    have : r t = 0 := Real.smoothTransition.zero_of_nonpos
      ((div_le_iff₀ hab).mpr (by linarith))
    simp [f, this]
  have fr (t) (ht : b ≤ t) : f t = y := by
    have : r t = 1 := Real.smoothTransition.one_of_one_le ((le_div_iff₀ hab).mpr (by linarith))
    simp [f, this]
  have cd : ContDiff ℝ 1 r := (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have e : f =ᶠ[𝓝 1] c := by filter_upwards [Iic_mem_nhds ha] using fl
  refine ⟨f, b, ha.trans hb,
    ((contDiff_const.sub cd).smul hc).add (cd.smul contDiff_const),
    (fl _ ha.le).trans he, e.deriv_eq.trans hd, ?_, fr⟩
  intro t ht
  rcases le_total t a with h | h
  · exact fl t h ▸ hm t ⟨ht, h⟩
  rcases le_total b t with h'|h'
  · rw [fr t h']
    exact hs b ⟨hb.le, le_rfl⟩ (right_mem_segment ..)
  exact hs t ⟨h, h'⟩ ⟨1 - r t, r t, sub_nonneg.mpr (Real.smoothTransition.le_one _),
    Real.smoothTransition.nonneg _, sub_add_cancel .., rfl⟩

lemma Reach.step (hr : Reach S x w y) (hs : segment ℝ y z ⊆ S) : Reach S x w z := by
  obtain ⟨c, b, hb, hc, he, hd, hm, hr⟩ := hr
  exact reach_blend hc he hd hb (lt_add_one b) (fun t ht => hm t ht.1)
    (fun t ht => by rwa [hr _ ht.1])

open Metric

lemma reach (ho : IsOpen S) (hm : ∀ y ∈ S, y 0 < x 0)
    (hin : ∀ᶠ y in 𝓝 x, y 0 < x 0 → y ∈ S) (hw : w 0 < 0)
    (hc : x ∈ closure (connectedComponentIn S z)) (hy : y ∈ connectedComponentIn S z) :
    Reach S x w y := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hin
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.mp hc r hr
  let c (t : ℝ) := x + (t - 1) • w
  let B := ball x r ∩ {y : V 4 | y 0 < x 0}
  have hb : Convex ℝ B :=
    (convex_ball _ _).inter (convex_halfSpace_lt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
  have sub : B ⊆ S := fun _ h => hr' h.1 h.2
  have hq' : q ∈ B := ⟨by rwa [mem_ball, dist_comm], hm _ (connectedComponentIn_subset _ _ hq)⟩
  have cd : ContDiff ℝ 1 c := by unfold c; fun_prop
  have ce : c 1 = x := by simp [c]
  have ct : Tendsto c (𝓝 1) (𝓝 x) := ce ▸ cd.continuous.tendsto 1
  obtain ⟨_, b, h₁, hn, he⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (ct (ball_mem_nhds x hr))
  obtain ⟨a, ha, hab⟩ := exists_between (Icc_mem_nhds_iff.mp hn).2
  have hi {t} (ht : 1 < t) (ht' : t ≤ b) : c t ∈ B := by
    refine ⟨he ⟨h₁.1.trans ht.le, ht'⟩, ?_⟩
    simpa [c] using mul_neg_of_pos_of_neg (sub_pos.mpr ht) hw
  have dd : deriv c 1 = w := by
    simpa only [c, one_smul] using
      ((((hasDerivAt_id' (1 : ℝ)).sub_const (1 : ℝ)).smul_const w).const_add x).deriv
  have start : Reach S x w q := reach_blend cd ce dd ha hab
    (fun _ h => sub (hi h.1 (h.2.trans hab.le)))
    (fun _ h => (hb.segment_subset (hi (ha.trans_le h.1) h.2) hq').trans sub)
  refine (isPreconnected_connectedComponentIn.induction₂
    (fun p q => Reach S x w p ↔ Reach S x w q) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hq hy).mp start
  intro p hp
  obtain ⟨s, hs, he⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (connectedComponentIn_subset _ _ hp))
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hs)] with u hu
  exact ⟨fun h => h.step (((convex_ball _ _).segment_subset (mem_ball_self hs) hu).trans he),
    fun h => h.step (((convex_ball _ _).segment_subset hu (mem_ball_self hs)).trans he)⟩

end

namespace Plan
variable {p : Plan} {y : V 4} {z : V 3}

lemma in_shaft (hz : z ∈ p.anchor) {t : ℝ} (ht : t ∈ Icc 0 1) :
    tx t z ∈ p.shaft := by
  refine ⟨?_, ?_⟩
  · simpa [middle]
  · simpa

lemma in_way (hz : z ∈ p.anchor) : tx p.gate z ∈ p.way :=
  Or.inr ⟨z, hz, rfl⟩

def through (m k : M4) (b : ℝ) (u : FlatState) : FlatState :=
  let x := tx b (sp u.1)
  (x, turn m k u.1 x * u.2)

/-- A drive in reference coordinates in two pieces, with matched signal
at the seam; thus just one helm for the entire drive. -/
structure Course (p : Plan) (y : V 4) where
  token : Token
  anchor : token.label ∈ p.anchor
  span : 1 < token.span
  left : ℝ → FlatState
  right : ℝ → FlatState
  start : left 0 = (tx 0 token.label, basis false p.mid (tx 0 token.label))
  column : ∀ t, (left t).1 = tx t token.label
  leftPitch : ∀ t ∈ Icc 0 1, pitch token.helm t (left t) = 1
  leftTrace : Trace p.mid token.helm left (Icc 0 1)
  seam : right 1 = through p.mid p.far p.gate (left 1)
  rightPitch : pitch token.helm 1 (right 1) < 0
  rightTrace : Trace p.far token.helm right (Icc 1 token.span)
  route : ∀ t ∈ Ioc 1 token.span, (right t).1 ∈ p.route
  finish : (right token.span).1 = y

lemma Good.course [ConnectAPI] [ParallelAPI] (h : p.Good) {q : V 4}
    (hq : q ∈ p.core) (hy : y ∈ connectedComponentIn p.route q) :
    Nonempty (Course p y) := by
  obtain ⟨_, hc, z, hz, rfl⟩ := h.path q hq
  have mid (t) (ht : t ∈ Icc 0 1) := h.mid _ (in_shaft hz ht)
  have cd : ContDiff ℝ 1 (fun t => tx t z) := contDiff_id.tx contDiff_const
  have dd (t : ℝ) : deriv (fun t => tx t z) t = tx 1 0 :=
    ((hasDerivAt_id' t).tx (hasDerivAt_const t z)).deriv
  obtain ⟨v, F, Fs, tr, hv⟩ := follow zero_lt_one cd (fun t ht => metricAt (mid t ht))
    ((mid 0 (by norm_num)).self_of_nhds.basis_det false)
  simp only [dd] at hv
  have h₁ := (mid 1 (by norm_num)).self_of_nhds
  have h₂ := h.far _ (in_way hz)
  let R := turn p.mid p.far (tx 1 z) (tx p.gate z)
  have iw : (R *ᵥ tx 1 0) 0 < 0 :=
    Alignment.inward h₁ h₂.self_of_nhds _ (by simp)
  obtain ⟨c, b, hb, ck, cs, dc, mem, ce⟩ := reach h.route
    (by simpa using h.beyond)
    (by simpa using h.inward _ ⟨z, hz, rfl⟩) iw hc hy
  have way (t) (ht : t ∈ Icc 1 b) : c t ∈ p.way := by
    rcases ht.1.eq_or_lt with rfl | lt
    · rw [cs]; exact in_way hz
    · exact Or.inl (mem _ lt)
  have m₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have det : (R * F 1).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (turn_det h₁ h₂.self_of_nhds) (hv 1 m₁).1
  obtain ⟨w, G, Gs, tr', hw⟩ := follow hb ck
    (fun t ht => metricAt (h.far _ (way _ ht))) det
  have vel := (hw 1 ⟨le_rfl, hb.le⟩).2.trans dc
  have same : v.signal 1 = w.signal 1 := by
    refine Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)) ?_
    rw [← Gs, vel, Gs, ← Matrix.mulVec_mulVec, (hv _ m₁).2]
  obtain ⟨u, hu, hu'⟩ := helm_join same
  refine ⟨⟨⟨z, u, b, zero_lt_one.trans hb⟩, hz, hb, (fun t => (tx t z, F t)),
    (fun t => (c t, G t)), Prod.ext rfl Fs, fun _ => rfl, ?_,
    tr.congr (fun _ ht => hu ht.2), ?_, ?_, tr'.congr (fun _ ht => hu' ht.1),
    (fun _ ht => mem _ ht.1), ce _ le_rfl⟩⟩
  · intro t ht
    change (F t *ᵥ u.signal t) 0 = _
    rw [hu ht.2, (hv _ ht).2, tx_zero]
  · simp [through, Gs, R, cs]
  · change (G 1 *ᵥ u.signal 1) 0 < 0
    rwa [hu' (show (1 : ℝ) ∈ Ici 1 from self_mem_Ici), vel]

lemma lip_tx {a : V 4 → ℝ} (ha : LipschitzWith 1 a) :
    LipschitzWith 1 (fun x => tx (a x) (sp x)) := by
  intro x y
  rw [edist_pi_le_iff]
  intro i
  dsimp only
  cases i using Fin.cases with
  | zero => rw [tx_zero, tx_zero]; exact ha x y
  | succ i => rw [tx_succ, tx_succ]; exact LipschitzWith.eval i.succ x y

def clip (x : V 4) := tx (min 1 (max 0 (x 0))) (sp x)
def cap (b : ℝ) (x : V 4) := tx (min b (x 0)) (sp x)

lemma clip_eq {x : V 4} (h : x 0 ∈ Icc 0 1) : clip x = x := by
  rw [clip, max_eq_right h.1, min_eq_right h.2, tx_sp]

lemma cap_eq {b : ℝ} {x : V 4} (h : x 0 ≤ b) : cap b x = x := by
  rw [cap, min_eq_right h, tx_sp]

lemma Good.clip_wall (h : p.Good) : Wall p.shaft clip := by
  refine ⟨lip_tx (((LipschitzWith.const _).min
    ((LipschitzWith.const _).max (LipschitzWith.eval 0))).weaken (by simp)),
    fun _ hx => clip_eq hx.1, ?_⟩
  intro x hx
  filter_upwards [(continuous_sp.tendsto x) (h.anchor.mem_nhds hx.2)] with y hy
  refine ⟨?_, ?_⟩
  · change clip y 0 ∈ Icc 0 1
    rw [clip, tx_zero]
    exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  · simpa [clip]

lemma Good.cap_wall (h : p.Good) : Wall p.way (cap p.gate) := by
  refine ⟨lip_tx (((LipschitzWith.const _).min (LipschitzWith.eval 0)).weaken (by simp)), ?_, ?_⟩
  · rintro x (hx | ⟨z, -, rfl⟩)
    · exact cap_eq (h.beyond x hx).le
    · exact cap_eq (by simp)
  · rintro x (hx | ⟨z, hz, rfl⟩)
    · filter_upwards [h.route.mem_nhds hx] with y hy
      rw [cap_eq (h.beyond y hy).le]
      exact Or.inl hy
    · filter_upwards [h.inward _ ⟨z, hz, rfl⟩,
        (continuous_sp.tendsto (tx p.gate z)) (h.anchor.mem_nhds (by simpa))]
        with y hy hz
      rcases lt_or_ge (y 0) p.gate with lt | ge
      · rw [cap_eq lt.le]
        exact Or.inl (hy lt)
      · rw [cap, min_eq_left ge]
        exact in_way hz

lemma germ_at {A : Type*} [TopologicalSpace A] {x : A} {u : ℕ → A}
    (hu : Tendsto u atTop (𝓝 x)) {P : ℕ → A → Prop}
    (he : ∀ᶠ q in atTop ×ˢ 𝓝 x, P q.1 q.2) :
    ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (u i), P i z := by
  obtain ⟨_, hN, _, hU, h⟩ := mem_prod_iff.mp he
  filter_upwards [hN, hu.eventually (eventually_eventually_nhds.mpr hU)] with i hi hz
  exact hz.mono fun y hy => @h (i, y) ⟨hi, hy⟩

variable {X : ℕ → Mission} {m f : Charts X} {a b : ℕ → M4}

/-- Both sets of chart readings in a sequence. -/
structure Seen (p : Plan) (X : ℕ → Mission) (m f : Charts X) (a b : ℕ → M4) : Prop where
  good : p.Good
  travel : Travels p X m f
  mid : Glass p.shaft p.mid false X m a
  far : Glass p.way p.far true X f b

lemma Good.seen (h : p.Good) (ht : Travels p X m f) :
    ∃ a b, Seen p X m f a b := by
  obtain ⟨a, ha⟩ := ht.mid.glass (fun _ hx => (h.mid _ hx).self_of_nhds) ht.valid
  obtain ⟨b, hb⟩ := ht.far.glass (fun _ hx => (h.far _ hx).self_of_nhds) ht.valid
  exact ⟨_, _, h, ht, ha, hb⟩

namespace Seen
variable (h : Seen p X m f a b) (c : Course p y)
include h

lemma cross {u : ℕ → FlatState} (hu : Tendsto u atTop (𝓝 (c.left 1)))
    (hu₁ : ∀ᶠ i in atTop, height (u i) = 1) :
    Tendsto (fun i => through (a i) (b i) p.gate (u i)) atTop (𝓝 (c.right 1)) ∧
    ∀ᶠ i in atTop, launch (X i) (f i) (through (a i) (b i) p.gate (u i)) =
      launch (X i) (m i) (u i) := by
  let x := (c.left 1).1
  let z := sp x
  have hz : z ∈ p.anchor := by simpa [z, x, c.column] using c.anchor
  have hx : x ∈ p.shaft := by dsimp only [x]; rw [c.column]; exact in_shaft c.anchor (by norm_num)
  have hy := in_way hz
  have ht : Tendsto (fun i => (u i).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hu
  have st : Tendsto (fun i => sp (u i).1) atTop (𝓝 z) := (continuous_sp.tendsto _).comp ht
  have sa := st.eventually (h.good.anchor.eventually_mem hz)
  have tu : Tendsto (fun i => (u i).1) atTop (𝓝[p.shaft] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [sa, hu₁] with i hi he
    refine ⟨?_, hi⟩
    change height (u i) ∈ Icc 0 1
    rw [he]; norm_num
  have ty : Tendsto (fun i => tx p.gate (sp (u i).1)) atTop (𝓝 (tx p.gate z)) :=
    ((continuous_const.tx continuous_id).tendsto z).comp st
  have tv := tendsto_nhdsWithin_iff.mpr ⟨ty, sa.mono (fun _ hi => in_way hi)⟩
  constructor
  · rw [c.seam]
    have turn_t := (h.far.basis_at hy tv).matrix_mul
      ((h.mid.basis_at hx tu).matrix_inv ((h.mid.clear _ hx).basis_det false))
    have tt := ty.prodMk_nhds (turn_t.matrix_mul ((continuous_snd.tendsto _).comp hu))
    exact tt
  filter_upwards [hu₁, h.mid.harbor_at hx tu, h.far.harbor_at hy tv, h.travel.valid,
    germ_at st (P := fun i z => m i (tx 1 z) = f i (tx p.gate z))
      (h.travel.gate _ hz)] with i hi hm hf hv he
  have eq : tx 1 (sp (u i).1) = (u i).1 := by rw [← hi, height, tx_sp]
  rw [← eq] at hm
  have hh := turn_launch hm hf hv he (u i).2
  rw [eq] at hh
  exact hh

variable [ConnectAPI]

lemma pass :
    ∃ w : ℕ → V 4, Tendsto w atTop (𝓝 y) ∧
      ∀ᶠ i in atTop, c.token.arrives (X i).g (X i).U (X i).σ (f i (w i)) := by
  let z := c.token.label
  let x := tx 0 z
  have hx : x ∈ p.shaft := in_shaft c.anchor (by norm_num)
  -- Up the shaft, meeting the gate at a time `s` converging to 1.
  have t₀ : Tendsto (fun i => (x, basis false (a i) x)) atTop (𝓝 (c.left 0)) := by
    rw [c.start]
    exact tendsto_const_nhds.prodMk_nhds (h.mid.basis_at hx (tendsto_const_nhdsWithin hx))
  obtain ⟨d, d₀, sh, dm⟩ := h.mid.replay h.good.clip_wall zero_le_one c.leftTrace
    (fun t ht => by rw [c.column]; exact in_shaft c.anchor ht) tendsto_const_nhds t₀
  have z₀ (i) : height (d i 0) = 0 := by simp [d₀, height, x]
  obtain ⟨s, hs, ev⟩ := sh.ascend (by simp [height, c.column]) c.leftPitch z₀
  obtain ⟨tw, gate⟩ := h.cross c (sh.at_time ⟨zero_le_one, le_rfl⟩ hs)
    (ev.mono (fun _ hi => hi.2.1))
  have up := dm _ hs (ev.mono (fun _ hi t ht => clip_eq (hi.2.2 t ht)))
  -- On through the way. Replay solved ambiently; near the start
  -- we move strictly down in far coordinates.
  have way (t) (ht : t ∈ Icc 1 c.token.span) : (c.right t).1 ∈ p.way := by
    rcases ht.1.eq_or_lt with rfl | lt
    · simpa [c.seam, through, c.column] using in_way c.anchor
    · exact Or.inl (c.route t ⟨lt, ht.2⟩)
  obtain ⟨e, e₀, sh', ef⟩ := h.far.replay h.good.cap_wall c.span.le c.rightTrace way hs tw
  have atgate : ∀ᶠ i in atTop, height (e i (s i)) = p.gate :=
    Eventually.of_forall fun i => by simp [e₀, height, through]
  have desc := sh'.descend c.span.le
    (fun t ht => h.good.beyond _ (c.route t ht)) c.rightPitch hs atgate
  have down := ef _ tendsto_const_nhds (desc.mono (fun _ hi t ht => cap_eq (hi t ht)))
  refine ⟨fun i => (e i c.token.span).1, ?_, ?_⟩
  · simpa only [c.finish] using! (continuous_fst.tendsto _).comp
      (sh'.at_time ⟨c.span.le, le_rfl⟩ tendsto_const_nhds)
  filter_upwards [ev, hs.eventually (ge_mem_nhds c.span), up, down, gate,
    h.travel.valid, (h.travel.mark _ c.anchor).curry,
    h.mid.harbor_at hx (tendsto_const_nhdsWithin hx)] with i hi ht hm hf hg hv he hh
  obtain ⟨q, hq, q₀, q₁⟩ := Drives.splice hi.1 ht hm hf (by simpa [e₀] using hg.symm)
  refine ⟨q, hq, ?_, by rw [q₁]; rfl⟩
  rw [q₀, Function.comp_apply, d₀]
  exact hh.tx_push hv he

end Seen
end Plan

end

/-! ## A finite test covering a compact core -/

section
namespace Plan

structure Beacon (p : Plan) where
  center : V 4
  course : Course p center
  post : Set (V 4)
  compact : IsCompact post
  mem : post ∈ 𝓝 center
  halo : post ⊆ p.halo

variable {p : Plan}

def Beacon.beam (b : Beacon p) :=
  {y | (lor true p.far).Chron p.route b.center y}

lemma Good.reg (h : p.Good) : (lor true p.far).Regular 2 p.route :=
  (Lor.regular_ofSlice (fun _ hx => (h.far _ (.inl hx)).self_of_nhds.1)
    h.route (fun _ hx => (h.far _ (.inl hx)).self_of_nhds.2.contDiffWithinAt)).reverse

variable [ConnectAPI] [ParallelAPI] [Lor.PathTheory]

lemma Good.cover_core (h : p.Good) :
    ∃ T : Set (Beacon p), T.Finite ∧ p.core ⊆ ⋃ b ∈ T, Beacon.beam b := by
  have op (b : Beacon p) : IsOpen b.beam := by
    apply isOpen_iff_mem_nhds.mpr
    exact fun _ hx => Lor.Chron.eventually_right hx h.reg.toGoodOn h.route
  have cov : p.core ⊆ ⋃ b : Beacon p, b.beam := by
    intro x hx
    have hh := h.cover hx
    have hr := h.within hh
    have ev : ∀ᶠ y in 𝓝 x, y ∈ p.halo ∧ y ∈ connectedComponentIn p.route x :=
      (h.halo.eventually_mem hh).and
        (h.route.connectedComponentIn.eventually_mem (mem_connectedComponentIn hr))
    obtain ⟨y, hy, hh', hc⟩ :=
      ((h.reg.toGoodOn.frequent_chron (h.route.mem_nhds hr)).2.and_eventually ev).exists
    obtain ⟨c⟩ := h.course hx hc
    obtain ⟨K, hk, hm, hs⟩ := exists_compact_subset h.halo hh'
    exact mem_iUnion.mpr ⟨⟨y, c, K, hk, mem_interior_iff_mem_nhds.mp hm, hs⟩, hy⟩
  obtain ⟨T, ht⟩ := h.compact.elim_finite_subcover Beacon.beam op cov
  exact ⟨T, T.finite_toSet, ht⟩

end Plan

public theorem api [ConnectAPI] [ParallelAPI] [Lor.PathTheory] : API := by
  constructor
  intro p h
  obtain ⟨T, ht, cov⟩ := h.cover_core
  let C := ⋃ b ∈ T, Plan.Beacon.post b
  let K := Token.test ((fun b : Plan.Beacon p => b.course.token) '' T)
  refine ⟨K, C, ht.isCompact_biUnion (fun b _ => b.compact),
    iUnion_subset fun b => iUnion_subset fun _ => b.halo, ?_⟩
  intro X m f travel
  obtain ⟨_, _, seen⟩ := h.seen travel
  have cover : ∀ᶠ i in atTop, ∀ x ∈ p.core, f i x ∈ K.hot (X i) := by
    refine Control.spread h.compact ?_
    intro x hx
    obtain ⟨b, hb, hy⟩ := mem_iUnion₂.mp (cov hx)
    obtain ⟨w, tw, he⟩ := seen.pass b.course
    filter_upwards [he.prod_inl _, seen.far.chron h.route subset_union_left hy tw]
      with q hp hq
    exact ⟨_, ⟨b, hb, rfl⟩, _, hp, hq⟩
  have safe : ∀ᶠ i in atTop, ∀ b ∈ T, ∃ y ∈ C,
      b.course.token.arrives (X i).g (X i).U (X i).σ (f i y) := by
    apply (eventually_all_finite ht).mpr
    intro b hb
    obtain ⟨w, tw, he⟩ := seen.pass b.course
    filter_upwards [he, tw b.mem] with i hp hm
    exact ⟨_, mem_iUnion₂.mpr ⟨b, hb, hm⟩, hp⟩
  filter_upwards [cover, safe, travel.valid] with i hc hs hv
  refine ⟨image_subset_iff.mpr (fun _ => hc _), ?_⟩
  rintro x ⟨_, ⟨b, hb, rfl⟩, he⟩
  obtain ⟨y, hm, hp⟩ := hs b hb
  exact ⟨y, hm, he.from_arrives hp hv⟩

end

end Joint.Recut.Alignment
end

public section
namespace Assembly.Joint
attribute [scoped instance] BlackHoleFormation.Joint.Recut.Alignment.api
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
