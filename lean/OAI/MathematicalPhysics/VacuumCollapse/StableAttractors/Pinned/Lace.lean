module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Chop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportGainDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.FilmData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleInterp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.Tools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# Recurrent high frequencies through a pole

On a long interval [0,T] compose HF identities after inserting
arbitrarily many smooth cutoffs. Demand the resulting mask sees
only rays repeatedly visiting a small tube about a continuing
point (the pole γ). The intervals and masks are standard; they
do not depend on the scale index. As in the HF theory, weak-null includes a bound.

1. At the upper working level (`workHi`), HF forces strict gain
   for an adequate mesh. Rays closely following γ inherit
   some damping (`taut_eventual`) by compactness from damping
   along γ itself. Use localizing masks to force HF transmission to
   see only such rays (`Laced`). We don't need an a priori estimate on repeated cutoff
   costs: each cutoff has high-frequency symbol with norm ≤1.

2. Functional-analytic kernel `Shade.Valid.signal`. A sequence of
   duals ℓ at t=0, composed with a fixed bounded observation-window
   operator m, has a **nonzero standard weak limit** (`Signal`)
   after normalization, provided

   * nonnegligible action on polynomial-cost tests;
   * can carry any weak-null sequence x around the pole preserving
     the ℓ∘m values (up to negligible errors) and matching `Laced`
     on the wave side.

   Indeed normalize ℓ∘m at polynomial cost. Assume pure defect
   (normalized Riesz representatives x converge weakly to zero).
   Propagate x. But the twist says the similarly scaled terminal
   functional has operator norm ≤1, while
   the propagated tests still pair to one in the limit yet have
   norm ≤1/2 in the limit by the laced gain.

Both sink and source exclusions will use this mechanism. At the sink, localize with m and show the limit
vanishes on smooth tests. At the source, use m=id and steer the limit
away.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set Filter Topology

section

open Wave Torus
open Ray (Phase)
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {B : LinearEq ι}
  {γ : ℝ → X 3} {k s t u δ T : ℝ} {z : Phase 3}

private lemma Closed.backdrop (h : Closed ⊤ B) : B.Backdrop ⊤ univ :=
  ⟨fun x _ => h.reg x trivial, fun t _ => h.per t, fun x _ => h.good x⟩

lemma Closed.ready (h : Closed ⊤ B) (I : Set ℝ) : HF.Ready B I :=
  .of_backdrop h.backdrop isOpen_univ le_top (subset_univ _)

private lemma Closed.track (h : Closed ⊤ B) (hz : z.2 ≠ 0) (s t : ℝ) :
    Track B true s t z :=
  h.backdrop.track le_top (subset_univ _) hz true

/-- Mirror evolution obeys the HF law of its limiting equation. -/
lemma Mirror.hf [DecidableEq ι] {A : ℋ (LinearEq ι)} (h : Mirror A B) {n : ℕ}
    (hn : 10 ≤ n) (hst : s < t) {x : ℋ (State ι)} (hx : HF.Weak (Y ι) n x) :
    HF B n s t x (relay A s t x) := by
  obtain ⟨_, _, hb⟩ := h.slab_bounds hst hn
  rw [← uIcc_of_le hst.le] at hb
  exact HF.evolve (h.limit.ready _) ⟨cv_const, cv_const, fun _ _ hc _ =>
    ⟨(h.cv hc).uc _ le_top, fun w _ => ((h.cv hc).cv w le_top).dom, (h.cv hc).lower le_top⟩⟩
    hb (fun _ => cv_const.dom) (by evt []; intro; positivity) hx

/-! ## Damping rays that repeatedly return near a pole -/

/-- A δ-dense set of crosshair hits: spatial ray near γ modulo the grid. -/
def Threads (γ : ℝ → X 3) (B : LinearEq ι) (δ s t : ℝ) (z : Phase 3) : Prop :=
  ∀ r ∈ Icc s t, ∃ u ∈ Icc s t, dist u r ≤ δ ∧
    (traj B.prin true s u z).1 ∈ orbit (Metric.closedBall (γ u) δ)

/-- HF contracts along rays threaded about γ. -/
def Taut [DecidableEq ι] (γ : ℝ → X 3) (B : LinearEq ι) (k δ T : ℝ) : Prop :=
  ∀ z : Phase 3, z.2 ≠ 0 → Threads γ B δ 0 T z → HF.gain B k 0 T z ≤ 1 / 2

namespace Lace
open Real

/-- Breaking lattice ambiguity: a limit crosshair hit within π is exact. -/
private lemma cv_cross {δ : ℋ ℝ} (hd : Cv δ 0) {x y : ℋ (X 3)} {a b}
    (hx : Cv x a) (hy : Cv y b)
    (hm : Ev (x ∈ orbit (Metric.closedBall y δ))) (hn : dist a b ≤ π) :
    a = b := by
  have h : Cv (dist x y + δ) (dist a b + 0) := (hx.dist hy).add hd
  have hlt : dist a b + 0 < 2 * π := by linarith only [hn, pi_pos]
  refine dist_le_zero.mp (le_of_tendsto_of_tendsto (hx.dist hy) hd ?_)
  change Ev (dist x y ≤ δ)
  evt [hm, h.eventually (gt_mem_nhds hlt)] with hm hh
  obtain ⟨k, hk⟩ := hm
  rw [Metric.mem_closedBall] at hk
  by_cases he : k = 0
  · simpa [he] using hk
  have h0 : dist (x + step k) x = ‖step k‖ := by simp [dist_eq_norm]
  linarith only [hk, hh, h0, norm_step_ge he, dist_triangle (x + step k) y x, dist_comm y x]

-- If a converging family of rays threads the pole with tolerance going to zero,
-- the limit ray follows the pole. We don't assume the tube can use one spatial chart:
-- start in the correct chart and use continuity to keep the same lift.

private lemma exact_ray (h : Closed ⊤ B) (hg : Continuous γ) {δ : ℋ ℝ} (hd : Cv δ 0)
    {Z : ℋ (Phase 3)} (hc : Cv Z z)
    (hz : z.2 ≠ 0) (hs : dist z.1 (γ 0) ≤ π)
    (hf : Ev (Threads γ B δ 0 T Z)) (ht : t ∈ Icc 0 T) :
    (traj B.prin true 0 t z).1 = γ t := by
  let f (r : ℝ) := dist (traj B.prin true 0 r z).1 (γ r)
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) (hn : f r ≤ π) : f r = 0 := by
    obtain ⟨u, hu⟩ := Ev.exists_iff.mp (hf.mono fun hp => hp r hr)
    have hv : Cv u r := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hu.mono (·.2.1)) hd)
    have p : Cv (traj B.prin true 0 u Z) (traj B.prin true 0 r z) :=
      Cv.post (cv_const.prodMk_nhds (hv.prodMk_nhds hc)) ((h.track hz 0 r).cAt (k := 1)
        (fun _ _ => ((h.reg _ trivial).lower le_top).fst)).continuousAt
    exact dist_eq_zero.mpr (cv_cross hd p.fst_nhds (hv.post hg.continuousAt) (hu.mono (·.2.2)) hn)
  apply dist_eq_zero.mp
  apply hi t ht
  by_contra! hgt
  have hf0 : f 0 ≤ π := by unfold f; rw [traj_self]; exact hs
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun r =>
    ((h.track hz 0 r).deriv.continuousAt.fst).dist hg.continuousAt
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc ht.1 hfc.continuousOn ⟨hf0, hgt.le⟩
  exact pi_ne_zero (he.symm.trans (hi r ⟨hr.1, hr.2.trans ht.2⟩ he.le))

-- Hence strict contraction on exactly following rays yields (by compactness)
-- contraction on rays hitting the tube often enough.

private lemma taut [DecidableEq ι] (h : Closed ⊤ B) (hg : Continuous γ)
    (exact_gain : ∀ z : Phase 3, z.2 ≠ 0 →
      (∀ t ∈ Icc 0 T, (traj B.prin true 0 t z).1 = γ t) →
      HF.gain B k 0 T z < 1 / 2) :
    ∃ δ > 0, Taut γ B k δ T := by
  unfold Taut
  by_contra! hn
  obtain ⟨δ, hd, hp⟩ := exists_follows (frequently_gt_nhds (0 : ℝ))
  have bad : Ev (∃ z ∈ Metric.closedBall (γ 0) π ×ˢ Metric.sphere 0 1,
      Threads γ B δ 0 T z ∧ 1 / 2 < HF.gain B k 0 T z) := by
    evt [hp] with hδ
    obtain ⟨z, hz, hr, he⟩ := hn _ hδ
    obtain ⟨q, hq, e, n, hn⟩ := HF.reduce_packet (h.ready _) k (γ 0) hz (s := 0) (t := T)
    refine ⟨q, hq, fun r hrt => ?_, e.symm ▸ he⟩
    obtain ⟨u, hu, hd, hx⟩ := hr r hrt
    exact ⟨u, hu, hd, (hn u (Icc_subset_uIcc hu)).symm ▸ (per_orbit _).mem hx n⟩
  obtain ⟨Z, hZ⟩ := Ev.exists_iff.mp bad
  obtain ⟨z, hz, hc⟩ := exists_cv_mem
    ((isCompact_closedBall ..).prod (isCompact_sphere ..)) (hZ.mono (·.1))
  have ne := Metric.ne_of_mem_sphere hz.2 one_ne_zero
  have exact_path (t) := exact_ray h hg hd hc ne hz.1 (hZ.mono (·.2.1)) (t := t)
  exact (exact_gain z ne exact_path).not_ge (ge_of_tendsto
    (hc.post (HF.ready_cont (h.ready _) k ne).2) (hZ.mono fun hz => hz.2.2.le))

end Lace

variable [DecidableEq ι]

/-- A model B agrees with A on an open set accumulating at each point of the pole.
Given regularity on both sides, this guarantees jet matching through the order used by transport. -/
def Glazed (A B : LinearEq ι) (γ : ℝ → X 3) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, X.cons t (γ t) ∈ closure (interior {y | B y = A y})

/-- Transport damping gives strict contraction for sufficiently long returns.
Block length independent of the chosen smooth model; tube radius may depend on it. -/
private theorem taut_eventual {A : LinearEq ι} {D : Set (X 4)} {L : ℝ}
    (hd : Aug.Decay D L A k) (hL : 0 < L) (hr : COn 2 A D)
    (hg : Continuous γ) (hm : ∀ t, X.cons t (γ t) ∈ D)
    (hp : Function.Periodic (fun t => A.prin (X.cons t (γ t))) L)
    (hq : (A.prin (X.cons 0 (γ 0))).Good) :
    ∀ᶠ n : ℕ in atTop, ∀ {B}, Closed ⊤ B → Glazed A B γ (n * L) →
      ∃ δ > 0, Taut γ B k δ (n * L) := by
  obtain ⟨C, hC, hb⟩ := HF.penalty_bound (ι := ι) {A.prin (X.cons 0 (γ 0))}
    isCompact_singleton (by simpa)
  filter_upwards [hd (1 / 4 / (C * C)) (by positivity)] with n hn
  intro B h hag
  apply Lace.taut h hg
  intro z hz hw
  let T : ℝ := n * L
  have hT : 0 ≤ T := by unfold T; positivity
  have ht := h.track hz 0 T
  have matchJet t (ht : t ∈ Icc 0 T) : JEq (X.cons t (γ t)) 2 A B :=
    (JEq.of_closure ((h.reg _ trivial).lower le_top) (hr _ (hm t)) (hag _ ht)).symm
  -- Exactly following ray: change the equation along the ray and apply damping there.
  obtain ⟨ht', he⟩ := ht.congr (M := A) (by
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [Ray.event, hw t ht]
    have j := matchJet t ht
    have p : JEq _ 2 A.prin B.prin := j.post contDiffAt_fst
    refine ⟨j.left.lower (by decide), p.left, p.value, ?_, congrArg Wave.Coeff.b j.value⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_eq_sum, fderiv_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (p.jets [i] (by norm_num)))
  have hst : Aug.Stays D A.prin 0 T true z := by
    refine ⟨hz, ht'.flows, fun t ht => ?_⟩
    rw [(he t (Icc_subset_uIcc ht)).1, Ray.event, hw t ht]
    apply hm
  -- Charge both endpoints to the same budget at time zero.
  have seam t (ht : t ∈ Icc 0 T) :
      B.prin (Ray.event t (traj B.prin true 0 t z)) = A.prin (X.cons t (γ t)) := by
    rw [Ray.event, hw t ht]
    exact congrArg Prod.fst (matchJet t ht).symm.value
  dsimp only [HF.gain]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul (hb _ ?_ _ hz) (hb _ ?_ _ ht.end_ne) (HF.penalty_nonneg ..) hC.le)
    (norm_nonneg _)) ?_
  · simpa [traj_self] using seam 0 ⟨le_rfl, hT⟩
  · rw [seam T ⟨hT, le_rfl⟩]
    simpa [nsmul_eq_mul] using! hp.nsmul n 0
  · rw [← (he T right_mem_uIcc).2.2 k]
    exact ((le_div_iff₀' (mul_pos hC hC)).mp (hn _ _ hst)).trans_lt (by norm_num)

section
open scoped Source.Config
open Focus Aug

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {K : Scale} {p : ℋ (Play c)}

/-- Our worlds satisfy the damping criterion at `workHi`. -/
theorem World.taut (h : World v K p)
    (hg : Continuous γ) (hp : Function.Periodic γ j.root.L)
    (hm : ∀ t, X.cons t (γ t) ∈ j.base.D) :
    ∀ᶠ n : ℕ in atTop, ∀ {B}, Closed ⊤ B → Glazed j.base.alignedEqn B γ (n * j.root.L) →
      ∃ δ > 0, Taut γ B (workHi c) δ (n * j.root.L) := by
  have q := h.deck.host
  have hd := q.damped (workHi c) workHi_working.1 (by budget c [])
  refine taut_eventual hd h.positive (fun x hx => ?_) hg hm ?_
    (q.solves.alignedEqn_good q.stage q.settings (hm 0))
  · exact (q.solves.alignedEqn_reg q.stage q.settings x hx).lower (by budget c [])
  intro t
  have he := q.solves.periodic.alignedEqn q.stage q.settings (X.cons t (γ t))
  rw [← X.cons_add, add_zero] at he
  change j.base.alignedEqn.prin (X.cons (t + j.root.L) (γ (t + j.root.L))) = _
  rw [hp]
  exact congrArg Prod.fst he

end

/-! ## Masked HF chains -/

/-- HF transfer threaded through small neighborhoods. -/
def Laced (γ : ℝ → X 3) (B : LinearEq ι) (k δ s t : ℝ) (x y : ℋ (State ι)) :=
  s ≤ t ∧ ∃ m : Phase 3 → ℝ, HF.Masked B k s t m x y ∧ (∀ z, |m z| ≤ 1) ∧
    ∀ z : Phase 3, z.2 ≠ 0 → m z ≠ 0 → Threads γ B δ s t z

namespace Laced

variable {x y w : ℋ (State ι)}

lemma trans (h : Laced γ B k δ s t x y) (h' : Laced γ B k δ t u y w)
    (hc : Closed ⊤ B) : Laced γ B k δ s u x w := by
  obtain ⟨hs, m, h, hm, hf⟩ := h
  obtain ⟨ht, m', h', hm', hf'⟩ := h'
  refine ⟨hs.trans ht, _, h.compose h', fun z => ?_, fun z hz he r hr => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm _)).trans (hm' _)
  obtain ⟨he, he'⟩ := mul_ne_zero_iff.mp he
  rcases le_total r t with hr' | hr'
  · obtain ⟨v, hv, g⟩ := hf z hz he r ⟨hr.1, hr'⟩
    exact ⟨v, ⟨hv.1, hv.2.trans ht⟩, g⟩
  · have p := (hc.track hz s t).toRayPath
    obtain ⟨v, hv, hδ, g⟩ := hf' _ p.end_ne he' r ⟨hr', hr.2⟩
    exact ⟨v, ⟨hs.trans hv.1, hv.2⟩, hδ, (p.traj_change (hc.track hz s v).toRayPath) ▸ g⟩

/-- One step: cut at s with a smooth spatial mask near the pole; then evolve. -/
private lemma step (hst : s ≤ t) (ht : t - s ≤ δ)
    {χ : X 3 → ℝ} (h : HF.Masked B k s s (fun z => χ z.1) x y)
    (hb : ∀ z, |χ z| ≤ 1) (hs : Function.support χ ⊆ orbit (Metric.closedBall (γ s) δ))
    (h' : HF B k s t y w) : Laced γ B k δ s t x w := by
  refine ⟨hst, _, h.compose h', fun z => ?_, fun z hz he r hr => ?_⟩
  · simpa using hb z.1
  · have hs' : s ∈ Icc s t := left_mem_Icc.mpr hst
    refine ⟨s, hs', (Real.dist_le_of_mem_Icc hs' hr).trans ht, ?_⟩
    rw [traj_self]
    exact hs (mul_ne_zero_iff.mp he).1

private lemma bound (h : Laced γ B k δ 0 T x y) (ht : Taut γ B k δ T) :
    HF.std ((Y ι).norm k y) ≤ 1 / 2 * HF.std ((Y ι).norm k x) := by
  obtain ⟨-, m, h, hm, hf⟩ := h
  apply h.bound (by norm_num)
  intro z hz
  by_cases he : m z = 0
  · rw [he, abs_zero, zero_mul]; norm_num
  · have hb := ht z hz (hf z hz he)
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      (mul_le_of_le_one_left (by norm_num) (hm z))

end Laced
end

/-! ## Weakly null augmented states -/

open Aug Scale HScale Wave.HF
open Wave (Y)
open ER (IdS)

variable {K : Scale} {c : Source.Config} {x y : ℋ (State c)} {k : ℕ}

/-- Bounded weak-null packets at the specified level. -/
abbrev Pale (k : ℕ) (x : ℋ (State c)) := Weak (Aug.level c) k x

namespace Pale

lemma wave (h : Pale k x) : Weak (Y IdS) k x.wave := by
  obtain ⟨r, hr⟩ := h.bd
  exact .of_small ⟨r, hr.mono fun hr => HScale.Bd.snd hr⟩
    (Small.iff_lim.mpr (LevelCv.wave (Small.iff_lim.mp (h.small (sub_one_lt _)))))

lemma make (h : Cv x.slots 0) (hw : Weak (Y IdS) k x.wave) : Pale k x := by
  obtain ⟨r, hr⟩ := ((desk_iff (b := k)).mpr h).bounded
  obtain ⟨s, hs⟩ := hw.bd
  refine .of_small ⟨r + s, ?_⟩ (Small.iff_lim.mpr (levelCv_iff.mpr
    ⟨h, Small.iff_lim.mp (hw.small (sub_one_lt _))⟩))
  evt [hr, hs] with hr hs
  exact hr.prod hs

lemma test (h : Pale k x) : Test K k x :=
  let ⟨r, hr⟩ := h.bd
  .of_bd (K.const_bd r).modt hr

-- On defect sequences the desk variables contribute no mass.

private lemma wave_norm (h : Pale k x) :
    Cv (x.norm k) (std ((Y IdS).norm k x.wave)) := by
  have hs : Cv x.slots 0 :=
    LevelCv.slots (Small.iff_lim.mp (h.small (sub_one_lt _)))
  have hd := ((desk_iff (b := k)).mpr hs).norm.add h.wave.cv_norm
  rw [HScale.norm_zero, zero_add] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.wave.cv_norm hd
    (h.has.mono fun hx => (HScale.Bd.snd hx.bd).norm_le)
    (h.has.mono fun hx => ((hasDesk _ _).bd.prod (HScale.Has.snd hx).bd).norm_le)

end Pale

/-! ## Pairing calculus -/

open Focus

section
variable {j : Job c} {v : j.Venue} {p : ℋ (Play c)} {D : Shade j K p}
  {a b d : ℋ ℝ} {z : ℋ (State c)}

namespace Shade

/-- Preservation to negligible error. -/
def Echo (D : Shade j K p) (a : ℋ ℝ) (x : ℋ (State c)) (b : ℋ ℝ) (y : ℋ (State c)) :=
  K.Negl (D.ℓ b y - D.ℓ a x)

lemma Echo.trans (e : D.Echo a x b y) (e' : D.Echo b y d z) : D.Echo a x d z :=
  Negl.trans e' e

lemma Echo.sub (h : K.Negl (D.ℓ a (y - x))) : D.Echo a x a y :=
  h.congr (Ev.all (map_sub ..))

lemma Echo.loud (e : D.Echo a x b y) (h : ¬ K.Negl (D.ℓ a x)) : ¬ K.Negl (D.ℓ b y) :=
  fun hn => h ((hn.sub e).congr (Ev.all (sub_sub_cancel ..)))

lemma Echo.cv (e : D.Echo a x b y) {μ : ℋ ℂ} (hm : K.Modt μ) {p : ℂ}
    (h : Cv (μ * D.ℓ a x) p) : Cv (μ * D.ℓ b y) p :=
  cv_transfer h (hm.smul_negl_sub e)

namespace Valid
variable (h : D.Valid v)
include h

lemma step (ha : ordinary.Dom a 1) (hx : Test K (workHi c) x)
    (ht : Ev (a ≤ b ∧ b ≤ a + j.root.L)) : D.Echo a x b (p.freeProp a b x) :=
  h.move ha ht (hx.lower work_working.2)

-- Iterating the twist: terminal pairings obey the same upper bound.

private lemma terminal (n : ℕ) : Ev (∀ (a : ℂ) (x : State c),
    ‖a * D.ℓ (n * j.root.L) x‖ ≤ ‖a * D.ℓ 0 x‖) := by
  evt [h.twist, h.disk] with ht hd
  intro a x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ht,
      LinearMap.smul_apply, smul_eq_mul, mul_left_comm, norm_mul]
    exact (mul_le_of_le_one_left (_root_.norm_nonneg _) hd.2).trans ih

end Valid
end Shade

/-! ## Getting an ordinary limit signal -/

/-- Weak limit of polynomial-cost rescalings of f. We only use nonvanishing,
continuity and the convergence property, so don't expose the representation of `note`. -/
structure Signal (K : Scale) (k : ℕ) (f : ℋ (State c → ℂ)) where
  μ : ℋ ℂ
  modt : K.Modt μ
  note : State c → ℂ
  loud : ∃ x : State c, x.Has k ∧ note x ≠ 0
  stable {u : ℋ (State c)} {x} : LevelCv (Aug.level c) k u x → Cv (note u) (note x)
  detect {u : ℋ (State c)} {x} : LevelCv (Aug.level c) k u x → Cv (μ * f u) (note x)

/-- By density we may assume the test detected by f is regular at all levels. -/
lemma loud_fast {f : State c → ℂ}
    (hf : ∀ {u : ℋ (State c)} {x}, LevelCv (Aug.level c) k u x → Cv (f u) (f x))
    (hn : ∃ x : State c, x.Has k ∧ f x ≠ 0) :
    ∃ x, (Aug.level c).Fast x ∧ f x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := hn
  have hd := dense_fast (Aug.level c) k ⟨x, hx⟩
  obtain ⟨u, hu, h⟩ := exists_follows (mem_closure_iff_frequently.mp hd)
  obtain ⟨i, hi, hne⟩ := (h.and ((hf (lim_val_iff.mpr hu)).eventually_ne hne)).exists
  exact ⟨_, hi, hne⟩

namespace Lace

variable {f : ℋ (State c → ℂ)}

open scoped InnerProductSpace

-- Normalize the Riesz representatives, using the witness to control rescaling.

private lemma unit
    (hf : Ev (∃ w : Aug.Space c k, ∀ x, ⟪w, x⟫_ℂ = f x.val))
    (test : ∃ x : ℋ (State c), Test K k x ∧ ¬ K.Negl (f x)) :
    ∃ (μ : ℋ ℂ) (v : ℋ (Aug.Space c k)), K.Modt μ ∧ Ev (‖v‖ = 1) ∧
      Ev (∀ x : Aug.Space c k, μ * f x.val = ⟪v, x⟫_ℂ) := by
  obtain ⟨w, hw⟩ := Ev.exists_iff.mp hf
  have hn : ¬ K.Negl ‖w‖ := by
    intro hs
    obtain ⟨x, hx, hn⟩ := test
    refine hn ((hs.mul_modt hx.norm).mono_norm ?_)
    evt [hw, hx.has] with hw hx
    exact (hw ⟨x, hx⟩) ▸ norm_inner_le_norm (𝕜 := ℂ) w ⟨x, hx⟩
  obtain ⟨_, h⟩ := not_negl_iff.mp hn
  let μ : ℋ ℂ := Complex.ofReal (‖w‖⁻¹)
  refine ⟨μ, μ • w,
    h.inv.modt.mono_norm (by evt []; simp [μ]), ?_, ?_⟩
  · evt [h.ne_zero] with hh
    rw [norm_smul]
    simpa [μ] using inv_mul_cancel₀ hh
  · evt [hw] with hw
    intro x
    rw [inner_smul_left, hw, Complex.conj_ofReal]

-- Take the weak limit of unit norm Riesz vectors.

private lemma residue {μ : ℋ ℂ} (hm : K.Modt μ) {v : ℋ (Aug.Space c k)}
    (hv : Ev (‖v‖ = 1))
    (hf : Ev (∀ x : Aug.Space c k, μ * f x.val = ⟪v, x⟫_ℂ))
    (hne : ¬ Pale k v.val) : Nonempty (Signal K k f) := by
  obtain ⟨_, ⟨v₀, _, rfl⟩, hw⟩ := exists_cv_mem (compact_weak 1)
    (x := fun L => L v) (hv.mono fun hv => ⟨v, hv.le, rfl⟩)
  have lim (L) := tendsto_pi_nhds.mp hw L
  have hv₀ : v₀ ≠ 0 := by
    rintro rfl
    apply hne
    refine .of_read (level_proper c) ⟨_, hv.mono fun hv => v.property.bd.mono hv.le⟩ fun i => ?_
    simpa only [map_zero] using! lim ((Aug.level c).coord _ i)
  let r := innerSL ℂ v₀
  refine ⟨μ, hm, r ∘ (Aug.level c).pack k, ⟨v₀.val, v₀.property, ?_⟩,
    fun hc => Cv.post hc.pack r.continuous.continuousAt, fun hc => ?_⟩
  · simpa [r, pack_of_val]
  · have hb : Spectral.Bound (fun i => innerSL ℂ (@v i)) curU :=
      ⟨1, hv.mono fun h => by simp [h]⟩
    have pt (y) : Cv (⟪v, y⟫_ℂ) (r y) := by
      simpa only [innerSL_apply_apply, inner_conj_symm] using!
        Cv.post (lim (innerSL ℂ y)) Complex.continuous_conj.continuousAt
    refine (hb.joint hc.pack (pt _)).congr' ?_
    filter_upwards [hf, hc.ev] with i hf hu
    rw [innerSL_apply_apply, ← hf, hu.pack_val]

end Lace

variable {γ : ℝ → X 3} {B : Wave.LinearEq IdS} {δ : ℝ}

/-- Extraction theorem for both poles; see the module introduction. -/
theorem Shade.Valid.signal (h : D.Valid v) {n : ℕ}
    (ht : Taut γ B (workHi c) δ (n * j.root.L))
    {m : State c → State c}
    (ho : ∃ C, (Aug.level c).Op (workHi c) (Aug.level c) (workHi c) m C)
    (hw : ∃ x : ℋ (State c), Test K (workHi c) x ∧ ¬ K.Negl (D.ℓ 0 (m x)))
    (hlace : ∀ x : ℋ (State c), Pale (workHi c) x → ∃ y : ℋ (State c),
      Pale (workHi c) y ∧ D.Echo 0 (m x) (n * j.root.L) (m y) ∧
      Laced γ B (workHi c) δ 0 (n * j.root.L) x.wave y.wave) :
    Nonempty (Signal K (workHi c) (D.ℓ 0 ∘ m)) := by
  -- Normalize. If defect-only, apply the laced propagation to this very sequence.
  obtain ⟨μ, u, hm, hu, e⟩ := Lace.unit (f := D.ℓ 0 ∘ m) (by
    obtain ⟨_, ho⟩ := ho
    obtain ⟨r, _, hr⟩ := h.bound (t := 0) cv_const.dom
    evt [hr] with hr
    let L := (D.ℓ 0 ∘ₗ HScale.Space.valLinear (Aug.level c) (work c)).mkContinuous
      r (fun x => hr x.val x.property)
    let q := L ∘L (Aug.level c).incl (Nat.cast_le.mpr work_working.2) ∘L ho.clm
    exact ⟨(InnerProductSpace.toDual ℂ _).symm q,
      fun x => InnerProductSpace.toDual_symm_apply⟩) hw
  refine Lace.residue hm hu e (fun hx => ?_)
  obtain ⟨y, hy, echo, hl⟩ := hlace _ hx
  -- y costs at most 1/2 in the limit.
  have hb := hl.bound ht
  rw [tendsto_nhds_unique hx.wave_norm (cv_const.congr' (hu.mono Eq.symm)), mul_one] at hb
  -- But the normalized voice still hears 1 at y, by hypothesis.
  have hi : Cv (μ * D.ℓ (n * j.root.L) (m y)) 1 := by
    refine echo.cv hm (cv_const.congr' ?_)
    filter_upwards [e, hu] with i e hu
    simpa [inner_self_eq_norm_sq_to_K, hu] using (e u).symm
  have hi := hi.norm
  rw [norm_one] at hi
  -- This is impossible since time-nL pairing costs no more.
  refine (hb.trans_lt (by norm_num : (1 : ℝ) / 2 < 1)).not_ge
    (le_of_tendsto_of_tendsto hi hy.wave_norm ?_)
  filter_upwards [h.terminal n, hy.has, e, hu] with i ht hy e hu
  apply (ht _ _).trans
  simpa only [← e, hu, one_mul] using! norm_inner_le_norm (𝕜 := ℂ) u ⟨y, hy⟩

end

/-! ## Spatial masks for building laced chains -/

open Torus
open scoped ContDiff

/-- A smooth unit-size spatial mask, ≡1 near C and supported in U modulo the lattice.
We always integrate it with an update of the slots (either drop them or keep them). -/
structure Scrim (C U : Set (X 3)) where
  χ : X 3 → ℝ
  per : Per χ
  reg : ContDiff ℝ ∞ χ
  size : ∀ z, |χ z| ≤ 1
  one : ∀ z ∈ C, ∀ᶠ w in 𝓝 z, χ w = 1
  edge : closure (cube 3 ∩ Function.support χ) ⊆ U

variable {C U : Set (X 3)}

/-- Make a scrim around a compact core inside the cube. -/
lemma scrim (hc : IsCompact C) (hi : ∀ z ∈ C, ‖z‖ < Real.pi) (hu : U ∈ 𝓝ˢ C) :
    Nonempty (Scrim C U) := by
  obtain ⟨f, reg, hk, hs, one, size⟩ := cutoff_compact hc
    (isOpen_interior.inter (isOpen_lt continuous_norm continuous_const))
    (subset_inter (subset_interior_iff_mem_nhdsSet.mpr hu) (fun _ => hi _))
  have eq : EqOn (roll f) f (cube 3) :=
    roll_eqOn_cube fun _ hy => mem_cube_of_lt (hs (subset_tsupport _ hy)).2
  refine ⟨roll f, per_roll _, contDiff_roll hk reg, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨n, hn⟩ := (existsUnique_cube z).exists
    rw [← per_roll f z n, eq hn, abs_of_nonneg (size _).1]
    exact (size _).2
  · intro z hz
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hi _ hz)),
      one z hz] with w hw e
    rw [eq (mem_cube_of_lt hw), e]
  · apply subset_trans (closure_mono (show _ ⊆ Function.support f from ?_))
    · exact fun _ hz => interior_subset (hs hz).1
    · exact fun _ hz he => hz.2 ((eq hz.1).trans he)

variable {γ : ℝ → X 3} {B : Wave.LinearEq IdS} {δ s t : ℝ}

namespace Scrim

variable (σ : Scrim C U) (keep : Bool)

/-- Cut off wave and optionally drop slots. -/
def mask : State c → State c :=
  chop keep (fun z => σ.χ z)

private lemma test : Torus.Test (fun z => (σ.χ z : ℂ)) :=
  ⟨σ.per.comp _, Complex.ofRealCLM.contDiff.comp σ.reg⟩

lemma op (c : Source.Config) (b : ℝ) :
    ∃ M, (Aug.level c).Op b (Aug.level c) b (σ.mask keep) M :=
  chop_op_test keep c b σ.test

lemma pale (hx : Pale k x) : Pale k (σ.mask keep x) :=
  let ⟨_, hi⟩ := σ.op keep c k
  let ⟨_, lo⟩ := σ.op keep c (k - 1)
  hx.op (Ev.all hi) (Ev.all lo)

lemma read {x : State c} (hx : x.Has (workHi c)) (z) :
    (σ.mask keep x).decode.pair z = σ.χ z • x.decode.pair z := by
  rw [mask, chop_pair_test keep σ.test five_workHi hx, Complex.coe_smul]

/-- The basic lacing operation: cut and transfer. -/
lemma lace {w : ℋ (Wave.State IdS)} (hB : Closed ⊤ B)
    (hst : s ≤ t) (hd : t - s ≤ δ) (hx : Pale k x)
    (h : Wave.HF B k s t (σ.mask keep x).wave w)
    (hs : U ⊆ Metric.closedBall (γ s) δ) :
    Laced γ B k δ s t x.wave w := by
  refine Laced.step hst hd (.cut (hB.ready _) hx.wave σ.χ
    (fun _ _ => σ.reg.contDiffAt) σ.per) σ.size ?_ h
  intro z hz
  obtain ⟨n, hn⟩ := (existsUnique_cube z).exists
  exact ⟨n, hs (σ.edge (subset_closure ⟨hn, (σ.per z n).trans_ne hz⟩))⟩

end Scrim

/-- String short transfers along a compact interval. -/
lemma link {R : ℝ → ℝ → Prop} (hst : s < t) (hd : 0 < δ)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (small : ∀ {a b}, s ≤ a → a < b → b ≤ t → b - a < δ → R a b) :
    R s t := by
  refine (ST.propagate_rel (fun a b => a = b ∨ R a b) hst.le ?_ ?_).resolve_left hst.ne
  · rintro _ _ _ _ _ (rfl | h) q
    · exact q
    · exact q.elim (fun e => .inr (e ▸ h)) (fun q => .inr (trans h q))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hd)] with b hb hd
    exact ⟨fun h => h.eq_or_lt.imp_right (fun h =>
        small hb.1 h ha.2 ((Real.sub_le_dist _ _).trans_lt ((dist_comm ..).trans_lt hd))),
      fun h => h.eq_or_lt.imp_right (fun h =>
        small ha.1 h hb.2 ((Real.sub_le_dist _ _).trans_lt hd))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
