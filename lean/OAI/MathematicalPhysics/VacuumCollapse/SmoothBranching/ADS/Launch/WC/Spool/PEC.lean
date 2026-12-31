module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Commit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Extend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# Solving around a trial for wall correction

Part of `Matter`: evolution around a trial via the reduced PEC system.
See ADS `aexit`, launch theorem; SB ADg.

Here we package the PDE estimates and propagation needed for evolving
around trial fields, with appropriate forcing. The trials we will use to
obtain genuine launches are not vacuum, but can be developed (via lift
and gauge) as trials for this solver. Their reduced vacuum residuals are
small in the intended exterior; away from it we can prescribe an artificial
force which cancels their residual. This leads to a sharp estimate, with
genuine vacuum recovered where required.

Throughout this solver, time is centered at the launching time. The ball
of radius π/2 is fixed. We use both time directions. All estimates are
for jets on the closed ball (not a neighborhood) unless stated otherwise.

In this file:

* A solver on a fixed macroscopic tube. Obtained from WP existence at
  each finite order with uniqueness on slabs. This gives simultaneous
  all-order estimates; the bounds may be in an arbitrary budget (for
  example, allowing losses in a scale).
* For comparison between solutions, we can solve with one solution as
  the guide for the other, using a fixed shadow (boundary condition).
  The comparison estimate also gives ordinary continuity.
* Propagation regions in which: (i) full equations are recovered,
  given constraints on the launching slice; (ii) the solution stays
  unchanged from the trial, if it already solves.

Some main names:

* `Kit` (problem with trial state `v`); `Ready` (data hypotheses);
  `Run` (successful solve); `solve` (canonical choice); `output`
  (resulting compact metric).
* `Play` (criterion with quantitative PEC error); `Play.output_cost`
  (cost to go from trial's metric to solution).
* `Together` (criterion for comparison); `Together.outputs`;
  `tends_output`.
* `Played` (ordinary-scale setting post-solver); `Played.recover`,
  `Played.agree_wedge`, `Played.agree_box`.

We use half-durations 4 (canonical solution) and 3 (final comparison)
as the macroscopic slab needed will have half-duration 2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Sweep Ultra CEFE _root_.Set _root_.Filter
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Geometry of the fixed slab -/

def drum : Drum := .ball (π / 2) (half_pos Real.pi_pos)

abbrev tube := drum.tube

def box (t : ℝ) : Set (V 4) := {p | |p 0| ≤ t ∧ p ∈ tube}

/-- Like membership in `box`, but open in time. -/
structure InBox (t : ℝ) (p : V 4) : Prop where
  time : |p 0| < t
  mem : p ∈ tube

variable {s t : ℝ} {p : V 4}

theorem box_compact (t : ℝ) : IsCompact (box t) := compact_box t

theorem InBox.mono (h : InBox s p) (l : s ≤ t) : InBox t p :=
  ⟨h.time.trans_le l, h.mem⟩

theorem InBox.hood (h : InBox t p) : ∀ᶠ q in 𝓝[tube] p, InBox t q :=
  ((continuous_apply _).abs.continuousWithinAt.eventually (gt_mem_nhds h.time) |>.and
    eventually_mem_nhdsWithin).mono fun _ h => ⟨h.1, h.2⟩

theorem InBox.wall (h : InBox t p) : ∀ᶠ q in 𝓝[drum.wall] p, InBox t q :=
  h.hood.filter_mono (nhdsWithin_mono _ drum.wall_subset_tube)

theorem box_sub (h : p ∈ box s) (l : s < t) : InBox t p :=
  ⟨h.1.trans_lt l, h.2⟩

theorem in_bottom {x : V 3} (hx : x ∈ drum.base) (ht : 0 < t) : InBox t (tx 0 x) :=
  ⟨by rwa [tx_zero, abs_zero], Drum.tx_mem_tube.mpr hx⟩

theorem sliced_of_sol {P : Problem} {u : V 4 → State} (h : P.Sol drum u p) :
    Sliced (P.metric u p) :=
  h.thread.toTimeFrame.sliced

/-- A local time orientation toward the point from the bottom. -/
structure Arrow (p : V 4) (g l : Lor (flat 4)) (a : ℝ) : Prop where
  unit : |a| = 1
  time : ∀ᶠ q in 𝓝 p, |q 0| = a * q 0
  causal {q v : V 4} : l.causal q v → g.causal q (a • v)

theorem drained {g : Lor (flat 4)} {K : Set (V 4)} (hc : IsCompact K)
    (hs : K ⊆ tube)
    (hd : ∀ p ∈ K, ∀ {l a}, Arrow p g l a → Down drum l K p) :
    Drained drum g K where
  compact := hc
  sub := hs
  pos p hp h := hd p hp (a := 1) {
    unit := abs_one
    time := ((continuous_apply _).continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ h => (abs_of_pos h).trans (one_mul _).symm
    causal := by simp only [one_smul]; exact fun h => h }
  neg p hp h := hd p hp (a := -1) {
    unit := by rw [abs_neg, abs_one]
    time := ((continuous_apply _).continuousAt.eventually (gt_mem_nhds h)).mono
      fun _ h => (abs_of_neg h).trans (neg_one_mul _).symm
    causal := by simp only [neg_one_smul]; exact fun h => (Cone.reverse_causal ..).mp h }

def tick : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

theorem drained_box {P : Problem} {u : V 4 → State} (hst : s < t)
    (hu : ∀ p, InBox t p → P.Sol drum u p) : Drained drum (P.lor u) (box s) := by
  refine drained (box_compact _) (fun _ h => h.2) ?_
  intro p hp l a ha
  let f : V 4 →L[ℝ] ℝ := a • tick
  refine down_barrier (f := f) ?_ ?_
  · filter_upwards [(box_sub hp hst).hood] with q hq
    refine wTimeAt_of_fderiv f.contDiff.contDiffAt (fun v hv => ?_)
    rw [f.hasFDerivAt.fderiv]
    exact (sliced_of_sol (hu q hq)).causal_nonneg (ha.causal hv)
  · filter_upwards [eventually_mem_nhdsWithin, ha.time.filter_mono nhdsWithin_le_nhds]
      with q hq h hf
    exact ⟨(le_of_eq h).trans ((le_trans hf ha.time.self_of_nhds.ge).trans hp.1), hq⟩

/-! ## A slab problem with fixed shadow and prescribed force -/

section Solver
open Ultra.Extensions Ultra.NearJet.Extensions

abbrev Stream := V 4 → State
abbrev Shade := V 4 → Shadow

/-- `v` is the package's trial field; in particular it gives the bottom data. -/
structure Kit where
  a : V 4 → TAlg
  v : Stream
  force : Stream

def Kit.problem (k : Kit) (z₀ : Shade) : Problem where
  a := k.a
  shadow := z₀
  force := k.force ∘ Prod.fst

def slice (w : Stream) : V 3 → State := w ∘ tx 0

/-- Input data. No estimate hypotheses here, but require the corner
condition, and the trial respects the boundary condition at all times.
`z₀` is a fixed shadow, the same between trials to be compared. -/
structure Ready (z₀ : Shade) (k : Kit) : Prop where
  nice (p : V 4) : p ∈ tube → (k.problem z₀).Nice drum p
  gauge (p : V 4) : p ∈ tube → Smooth k.a p
  trial (p : V 4) : p ∈ tube → Smooth k.v p
  gap (p : V 4) : p ∈ drum.wall → (k.problem z₀).gap drum k.v p = 0
  corner (x : V 3) : x ∈ drum.rim → (k.problem z₀).Corner drum (slice k.v) x

/-- Successful solve over the slab with half-duration t. -/
structure Run (z₀ : Shade) (k : Kit) (t : ℝ) (u : Stream) : Prop where
  sol (p : V 4) : InBox t p → (k.problem z₀).Sol drum u p
  smooth (p : V 4) : InBox t p → Smooth u p
  bottom (x : V 3) : x ∈ drum.base → u (tx 0 x) = k.v (tx 0 x)

def solve (z₀ : Shade) (k : Kit) : Stream := Classical.epsilon (Run z₀ k 4)

variable {z₀ : Shade}

section Run

variable {k : Kit} {u w : Stream}

theorem smooth_slice {x : V 3} (hw : Smooth w (tx 0 x)) : Smooth (slice w) x :=
  hw.comp (smooth_of (contDiff_const.tx contDiff_id))

theorem Ready.edge (h : Ready z₀ k) {x : V 3} (hx : x ∈ drum.base) :
    Smooth (slice k.v) x :=
  smooth_slice (h.trial _ (Drum.tx_mem_tube.mpr hx))

theorem Run.mono (hu : Run z₀ k t u) (l : s ≤ t) : Run z₀ k s u :=
  ⟨fun p hp => hu.sol p (hp.mono l), fun p hp => hu.smooth p (hp.mono l), hu.bottom⟩

theorem Run.unique_on [Propagation] (hu : Run z₀ k t u) {K : Set (V 4)}
    (hsub : ∀ p ∈ K, InBox t p)
    (hd : Drained drum ((k.problem z₀).lor u) K)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[tube] p, (k.problem z₀).Sol drum w q)
    (hb : ∀ x ∈ drum.base, w (tx 0 x) = k.v (tx 0 x)) (hp : p ∈ K) :
    u =ᶠ[𝓝[tube] p] w :=
  Propagation.unique rfl hd.toEmpty
    (fun p h => ((hsub p h).hood.mono (fun q => hu.sol q)).and (hw p h))
    (fun _ _ => eventually_mem_nhdsWithin.mono fun y hy =>
      (hu.bottom y hy).trans (hb y hy).symm)
    (fun _ h => h.elim) p hp

theorem Run.unique [Propagation] (hu : Run z₀ k t u)
    (hw : Run z₀ k t w) (hp : InBox t p) : u =ᶠ[𝓝[tube] p] w :=
  hu.unique_on (fun _ h => box_sub h hp.time) (drained_box hp.time hu.sol)
    (fun _ h => (box_sub h hp.time).hood.mono (fun q => hw.sol q))
    hw.bottom ⟨le_rfl, hp.mem⟩

end Run

variable {b : Budget} {A : Hy ℝ}

/-! ## Estimates from existence plus uniqueness -/

section Estimates

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Standard-order estimates are unaffected by through-wall choices. -/
theorem jet_on {S : Set E} (hs : UniqueDiffOn ℝ S)
    {x : Hy E} (hx : Ev (x ∈ S)) {f g : Hy (E → F)} {n : ℕ}
    (hg : Ev (ContDiffAt ℝ n g x))
    (hf : JetAt b n A f x) (e : Ev (g =ᶠ[𝓝[S] x] f)) :
    JetAt b n A g x := by
  apply JetAt.of_bound hf.bound
  filter_upwards [hg, hx, hf.cd, e] with i hg hx hf e
  exact ⟨hg, le_of_eq (by rw [← jnormWithin_eq_jnorm hs hx hg,
    jnormWithin_congr e hx, jnormWithin_eq_jnorm hs hx hf])⟩

theorem all_on {S : Set E} (hs : UniqueDiffOn ℝ S)
    {x : Hy E} (hx : Ev (x ∈ S)) {f g : Hy (E → F)}
    (hg : Ev (Smooth g x))
    (hf : AllJetAt b A f x) (e : Ev (g =ᶠ[𝓝[S] x] f)) :
    AllJetAt b A g x :=
  fun n => jet_on hs hx (hg.mono fun h => h.cd_nat n) (hf n) e

/-- At any one order, absorb budget losses into the size parameter. -/
private theorem standardize (hA : Ev (0 < A)) (region : E → Prop)
    (n : ℕ) (f : Hy (E → F))
    (hf : ∀ x : Hy E, Ev (region x) → AllJetAt b A f x) :
    ∃ σ : Hy ℝ, σ ≲[b] A ∧ Ev (0 < σ) ∧
      ∀ x : Hy E, Ev (region x) → JetAt .base n σ f x := by
  obtain ⟨c, hc, hp, h⟩ := jetAt_uniform b region (fun _ => n) (fun _ => A)
    (fun _ => f) (fun x => x) (fun x hx => hf x hx n)
  refine ⟨c * A, ?_, (hp.and hA).mono fun h => mul_pos h.1 h.2,
    fun x hx => .of_bound (.refl (c * A)) ?_⟩
  · simpa only [one_mul] using hc.mul (.refl A)
  filter_upwards [h, hx, hA] with i h hx hA
  simpa only [abs_of_pos hA] using h x hx

end Estimates

structure Scores (z₀ : Shade) (k : Hy Kit) (b : Budget) (A : Hy ℝ)
    (w : Hy Stream) (p : Hy (V 4)) : Prop where
  smooth : Ev (Smooth w p)
  gauge : AllJetAt .base 1 k.a p
  force : AllJetAt .base 1 k.force p
  bounded : AllJetAt .base 1 w p
  robust : Robust ((k.problem z₀).cof w p)
  residual : AllJetAt b A ((k.problem z₀).resid w) p

/-- A PEC guide. This can differ from the original trial of the package.
To compare two solutions, we'll use one as a guide for the other. -/
structure Drive (z₀ : Shade) (k : Hy Kit) (b : Budget) (A : Hy ℝ)
    (w : Hy Stream) (t : ℝ) : Prop where
  ready : Ev (Ready z₀ k)
  pos : Ev (0 < A)
  small : A ≺[b] 1
  scores {p : Hy (V 4)} : Ev (InBox t p) → Scores z₀ k b A w p
  bc : Ev (∀ p, InBox t p → p ∈ drum.wall → (k.problem z₀).gap drum w p = 0)
  bottom {x : Hy (V 3)} : Ev (x ∈ drum.base) → AllJetAt b A (slice w - slice k.v) x

variable {k : Hy Kit} {w : Hy Stream}

theorem halo_in (hst : s < t) {p : Hy (V 4)} (hp : drum.Halo (box s) p) :
    Ev (InBox t p) := by
  obtain ⟨q, hq, hn⟩ := hp.near
  have hm : Near (𝓝[tube] q) p := hn.within hp.mem
  exact hm.ev (box_sub hq hst).hood

theorem halo_self {p : Hy (V 4)} (hp : Ev (InBox s p)) : drum.Halo (box s) p :=
  ⟨hp.mono (fun h => h.mem),
    (box_compact s).exists_near (hp.mono fun h => ⟨h.time.le, h.mem⟩)⟩

theorem halo_tx {x : Hy (V 3)} (h : drum.Halo (box s) (tx 0 x)) : Ev (x ∈ drum.base) :=
  h.mem.mono fun h => Drum.tx_mem_tube.mp h

namespace Drive

variable (h : Drive z₀ k b A w t)

include h

private theorem fine (s : ℝ) :
    Fine drum (box s) (k.problem z₀) (slice k.v) where
  time _ hp := (h.ready.and hp.mem).mono fun a => a.1.gauge _ a.2
  bottom _ hx := (h.ready.and (halo_tx hx)).mono fun a => a.1.edge a.2

/-- For fixed finite regularity order, the WP trial criterion applies.
The size σ below may absorb budget losses and depend on the order.
Here we prepare a WP trial of order n, later to be taken as the required
regularity price. -/
private theorem do_trial (hst : s < t) (n : ℕ) :
    ∃ σ : Hy ℝ, σ ≲[b] A ∧ Trial drum (box s) n σ (k.problem z₀) (slice k.v) w := by
  obtain ⟨R, hR, pR, res⟩ := standardize h.pos (InBox t) (n - 1) ((k.problem z₀).resid w)
    fun _ hp => (h.scores hp).residual
  obtain ⟨B, hB, pB, edge⟩ := standardize h.pos (· ∈ drum.base) n (slice w - slice k.v)
    fun _ hx => h.bottom hx
  have small : (R + B) ≺[b] 1 := fun e => h.small (e.trans (hR.add hB))
  refine ⟨R + B, hR.add hB, {
    compact := box_compact s
    sub := fun _ h => h.2
    pos := (pR.and pB).mono fun h => add_pos h.1 h.2
    small := small.strict
    nice := fun _ hp => (h.ready.and hp.mem).mono fun a => a.1.nice _ a.2
    α_bound := .refl 1
    c_bound := .refl 1
    a_bound := fun _ hp => (h.scores (halo_in hst hp)).gauge n
    force_bound := ?_
    shadow_bound := ?_
    bound := fun _ hp => (h.scores (halo_in hst hp)).bounded n
    robust := fun _ hp => (h.scores (halo_in hst hp)).robust
    resid := fun _ hp => (res _ (halo_in hst hp)).mono
      (.of_le (pR.mono fun h => h.le) (pB.mono fun h => le_add_of_nonneg_right h.le))
    gap := ?_
    bottom := fun _ hx => (edge _ (halo_tx hx)).mono
      (.of_le (pB.mono fun h => h.le) (pR.mono fun h => le_add_of_nonneg_left h.le))
    corner := fun _ hx he => ((h.ready.and (halo_tx hx)).and he).mono fun ⟨⟨h, hx⟩, he⟩ =>
      ⟨h.gauge _ (Drum.tx_mem_tube.mpr hx), h.edge hx, h.corner _ he⟩
  }⟩
  · intro p hp τ hτ
    obtain ⟨_, _, hq⟩ := hp.near
    obtain ⟨C, hC⟩ := bound_one_iff.mp hτ
    obtain ⟨_, hn⟩ := exists_near_of_norm_le (x := τ) (C := C) hC
    exact (AllJetAt.of_near contDiffAt_fst (hq.prodMk hn)).comp_left
      (h.scores (halo_in hst hp)).force n
  · intro p hp he
    obtain ⟨q, _, hq⟩ := hp.near
    have hw := hq.closed drum.isClosed_wall he
    have hs : Smooth z₀ q := ev_const.mp (h.ready.mono fun a =>
      (a.nice q (drum.wall_subset_tube hw)).smooth_wall hw)
    exact AllJetAt.of_near hs.cd hq n
  · intro p hp he
    refine JetAt.zero.congr ?_
    filter_upwards [h.bc, halo_in hst hp, he] with i bc hp he
    exact (Drum.tendsto_retract he).eventually ((hp.wall.and eventually_mem_nhdsWithin).mono
      fun q h => bc q h.1 h.2)

private theorem finite [WP] (hs : 0 < s) (hst : s < t) (n : ℕ) :
    ∃ u : Hy Stream, Ev (Run z₀ k s u) ∧
      ∀ p : Hy (V 4), Ev (InBox s p) → JetAt b n A (u - w) p := by
  obtain ⟨σ, hσ, htrial⟩ := h.do_trial hst (Sweep.price n)
  obtain ⟨u, hu⟩ := WP.solve htrial
  refine ⟨u, ?_, fun p hp => ((hu.close p (halo_self hp)).mono_budget b.base_le).mono hσ⟩
  have hs₁ : Ev (∀ p, InBox s p → (k.problem z₀).Sol drum u p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => hu.sol _ (halo_self hp)
  have hs₂ : Ev (∀ p, InBox s p → Smooth u p) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => hu.smooth (h.fine s) _ (halo_self hp)
  have hb : Ev (∀ x ∈ drum.base, u (tx 0 x) = k.v (tx 0 x)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      hu.bottom _ (halo_self (hx.mono fun hx => in_bottom hx hs))
  filter_upwards [hs₁, hs₂, hb] with i a b c using ⟨a, b, c⟩

theorem solved [WP] (ht : 4 < t) : Ev (Run z₀ k 4 (solve z₀ k)) := by
  obtain ⟨u, hu, -⟩ := h.finite (by norm_num) ht 0
  exact hu.mono fun hu => Classical.epsilon_spec ⟨_, hu⟩

/-- Simultaneous all-order estimates: compare an already chosen solution
to the finite-order WP solution, using uniqueness. -/
theorem close [WP] [Propagation] (hs : 0 < s) (hst : s < t)
    {u : Hy Stream} (hu : Ev (Run z₀ k s u)) {p : Hy (V 4)} (hp : Ev (InBox s p)) :
    AllJetAt b A (u - w) p := by
  have hw := (h.scores (hp.mono fun hp => hp.mono hst.le)).smooth
  intro n
  obtain ⟨u', hu', hcost⟩ := h.finite hs hst n
  refine jet_on drum.uniqueDiffOn_tube (hp.mono fun hp => hp.mem) ?_ (hcost p hp) ?_
  · filter_upwards [hu, hp, hw] with i hu hp hw
    exact ((hu.smooth _ hp).sub hw).cd_nat n
  filter_upwards [hu, hu', hp] with i hu hu' hp
  exact (hu.unique hu' hp).sub (EventuallyEq.refl ..)

end Drive

/-! ## Comparing two solutions via residual estimates -/

variable {q : Hy (V 4)} {k' : Hy Kit} {k₀ : Kit}
  {u u' : Hy Stream} {u₀ : Stream}

theorem slow_couple {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : Hy (V 4 → E)} {f₀ : V 4 → E} (h : Couple b A f g f₀ q p) :
    Couple b A (slowParts 1 f) (slowParts 1 g) (slowParts 1 f₀) q p :=
  Couple.pi h.left.point fun i =>
    (Couple.standard h.left.point contDiffAt_const).smul (h.pd i)

/-- Unforced residual. -/
def nominal (a : V 4 → TAlg) (w : Stream) : Stream :=
  ({a} : Problem).resid w

def legsField (a : V 4 → TAlg) (w : Stream) : Tensor :=
  ({a} : Problem).cof w

def readout (a : V 4 → TAlg) (w : Stream) : Tensor :=
  ({a} : Problem).metric w

lemma resid_eq (k : Kit) (z₀ : Shade) (w : Stream) :
    (k.problem z₀).resid w = nominal k.a w - k.force := by
  funext p
  simp only [Kit.problem, Problem.resid, Problem.cof, nominal, Problem.source,
    Function.comp_apply, Pi.sub_apply, sub_zero]

section Slot

variable {a a' : Hy (V 4 → TAlg)} {a₀ : V 4 → TAlg}

theorem couple_legs (ha : Couple b A a a' a₀ q p) (hu : Couple b A u u' u₀ q p) :
    Couple b A (legsField a u) (legsField a' u') (legsField a₀ u₀) q p :=
  (hu.prodMk ha).post cd_coframe.contDiffAt

theorem couple_read (ha : Couple b A a a' a₀ q p) (hu : Couple b A u u' u₀ q p) :
    Couple b A (readout a u) (readout a' u') (readout a₀ u₀) q p :=
  (couple_legs ha hu).post cd_compactMetric.contDiffAt

theorem robust_of (ha : MatchJet a a₀ q p) (hu : MatchJet u u₀ q p)
    (ht : Thread (legsField a₀ u₀ p) 0) :
    Robust (legsField a u q) :=
  ⟨_, ht, (hu.near.prodMk ha.near).map_nhds
    ((cd_coframe (k := ∞)).continuous.continuousAt)⟩

private theorem nominal_eq (a : V 4 → TAlg) (u : Stream) :
    nominal a u =
      fun p => residOp (1, (a p, slowParts 1 a p), (u p, slowParts 1 u p), 0) := by
  funext p
  simp only [nominal, Problem.resid, Problem.cof, Problem.source, residOp]

theorem couple_nominal (ha : Couple b A a a' a₀ q p) (hu : Couple b A u u' u₀ q p)
    (ht : Thread (legsField a₀ u₀ p) 0) :
    Couple b A (nominal a u) (nominal a' u') (nominal a₀ u₀) q p := by
  have h0 := Couple.standard (b := b) (A := A) ha.left.point
    (contDiffAt_const (c := (0 : State)))
  have h1 := Couple.standard (b := b) (A := A) ha.left.point
    (contDiffAt_const (c := (1 : ℝ)))
  have h := h1.prodMk ((ha.prodMk (slow_couple ha)).prodMk
    ((hu.prodMk (slow_couple hu)).prodMk h0))
  simp only [nominal_eq]
  exact h.post (cd_residOp ht.det)

end Slot

theorem couple_resid (ha : Couple b A k.a k'.a k₀.a q p)
    (hf : Couple b A k.force k'.force k₀.force q p)
    (hu : Couple b A u u' u₀ q p)
    (ht : Thread (legsField k₀.a u₀ p) 0) :
    Couple b A ((k.problem z₀).resid u) ((k'.problem z₀).resid u')
      ((k₀.problem z₀).resid u₀) q p := by
  simp only [resid_eq]
  exact (couple_nominal ha hu ht).sub hf

/-- Comparing k to k', with common standard limit k₀. -/
structure Side (b : Budget) (A : Hy ℝ) (k k' : Hy Kit) (k₀ : Kit)
    (q : Hy (V 4)) (p : V 4) : Prop where
  gauge : Couple b A k.a k'.a k₀.a q p
  force : Couple b A k.force k'.force k₀.force q p
  trial : Couple b A k.v k'.v k₀.v q p

/-- One solution u' is known to converge to standard reference u₀. -/
structure SecondView (k₀ : Kit) (u' : Hy Stream) (u₀ : Stream)
    (q : Hy (V 4)) (p : V 4) : Prop where
  matchesJet : MatchJet u' u₀ q p
  thread : Thread (legsField k₀.a u₀ p) 0

theorem Side.scores (h : Side b A k k' k₀ q p)
    (h₂ : SecondView k₀ u' u₀ q p)
    (hu : Ev (Run z₀ k' 4 u')) (hq : Ev (InBox 4 q)) :
    Scores z₀ k b A u' q where
  smooth := (hu.and hq).mono fun a => a.1.smooth _ a.2
  gauge := h.gauge.left.all
  force := h.force.left.all
  bounded := h₂.matchesJet.all
  robust := robust_of h.gauge.left h₂.matchesJet h₂.thread
  residual := by
    have hc := couple_resid (z₀ := z₀) h.gauge h.force (.same h₂.matchesJet) h₂.thread
    intro n
    refine jet_on drum.uniqueDiffOn_tube (hq.mono fun h => h.mem)
      (hc.left n).cd (hc.cost n) ?_
    filter_upwards [hu, hq] with i hu hq
    filter_upwards [hq.hood] with x hx
    rw [Pi.sub_apply, (hu.sol x hx).eqn, sub_zero]

/-- Two data sets are close, with all coefficients also near a standard
limit in jets. Note A estimates differences, not cost of approximation
to the limit. -/
structure Together (b : Budget) (A : Hy ℝ) (k k' : Hy Kit) (k₀ : Kit) : Prop where
  pos : Ev (0 < A)
  small : A ≺[b] 1
  view {p : V 4} {q : Hy (V 4)} :
    InBox 4 p → Near (𝓝[tube] p) q → Side b A k k' k₀ q p

def Sees (k₀ : Kit) (u' : Hy Stream) (u₀ : Stream) : Prop :=
  ∀ {p : V 4} {q : Hy (V 4)}, InBox 4 p → Near (𝓝[tube] p) q → SecondView k₀ u' u₀ q p

theorem Run.sees {k₀ : Kit} {u₀ : Stream} (h : Run z₀ k₀ 4 u₀) : Sees k₀ u₀ u₀ :=
  fun hp hq => ⟨.standard hq.of_within (h.smooth _ hp).cd, (h.sol _ hp).thread⟩

/-- Use the second run as guide in solving for the first. No new corner
condition is required since it is a property of the data rather than
of the guide. There is no cost for boundary discrepancy since both
have the same shadow. -/
theorem Together.drive (h : Together b A k k' k₀)
    (hk : Ev (Ready z₀ k)) (hu : Ev (Run z₀ k' 4 u')) (h₂ : Sees k₀ u' u₀) :
    Drive z₀ k b A u' 3.5 where
  ready := hk
  pos := h.pos
  small := h.small
  scores hq := by
    have hm := halo_self hq
    obtain ⟨p, hp, hn⟩ := hm.near
    have hi := box_sub hp (t := 4) (by norm_num)
    exact (h.view hi (hn.within hm.mem)).scores (h₂ hi (hn.within hm.mem)) hu
      (halo_in (by norm_num) hm)
  bc := hu.mono fun hu p hp => (hu.sol p (hp.mono (by norm_num))).bc
  bottom {x} hx := by
    have hc : IsCompact drum.base := isCompact_rad_le _
    obtain ⟨x₀, hx₀, hn⟩ := hc.exists_near hx
    have ht := h.view (in_bottom hx₀ (by norm_num))
      ((hn.within hx).map (drum.tendsto_tx 0 x₀))
    have hv := ht.trial.symm.pre (MatchJet.standard hn (contDiffAt_const.tx contDiffAt_id))
    refine all_on drum.uniqueDiffOn_base hx ?_ hv.cost ?_
    · filter_upwards [hu, hx, hk] with i hu hx hk
      exact (smooth_slice (hu.smooth _ (in_bottom hx (by norm_num)))).sub (hk.edge hx)
    · filter_upwards [hu] with i hu
      filter_upwards [eventually_mem_nhdsWithin] with y hy
      exact congrArg (· - _) (hu.bottom y hy)

theorem Together.compare [WP] [Propagation] (h : Together b A k k' k₀)
    (hk : Ev (Ready z₀ k)) (hu : Ev (Run z₀ k 4 u)) (hu' : Ev (Run z₀ k' 4 u'))
    (h₂ : Sees k₀ u' u₀)
    (hp : InBox 3 p) (hq : Near (𝓝[tube] p) q) :
    Couple b A u u' u₀ q p :=
  Couple.mk' (h₂ (hp.mono (by norm_num)) hq).matchesJet h.small
    ((h.drive hk hu' h₂).close (by norm_num : (0 : ℝ) < 3) (by norm_num)
      (hu.mono fun h => h.mono (by norm_num)) (hq.ev hp.hood))

/-! ## Using the trial itself as guide -/

structure Preview (z₀ : Shade) (k : Hy Kit) (k₀ : Kit) (b : Budget) (A : Hy ℝ)
    (q : Hy (V 4)) (p : V 4) : Prop extends SecondView k₀ k.v k₀.v q p where
  gauge : MatchJet k.a k₀.a q p
  force : MatchJet k.force k₀.force q p
  residual : AllJetAt b A ((k.problem z₀).resid k.v) q

/-- Criterion: input near a standard setting, with error cost A. -/
structure Play (z₀ : Shade) (k : Hy Kit) (k₀ : Kit) (b : Budget) (A : Hy ℝ) : Prop where
  ready : Ev (Ready z₀ k)
  pos : Ev (0 < A)
  small : A ≺[b] 1
  preview {p : V 4} {q : Hy (V 4)} : p ∈ tube → Near (𝓝[tube] p) q →
    Preview z₀ k k₀ b A q p

namespace Play

variable (h : Play z₀ k k₀ b A)
include h

theorem drive : Drive z₀ k b A k.v 5 where
  ready := h.ready
  pos := h.pos
  small := h.small
  scores hq := by
    have hm := halo_self hq
    obtain ⟨p, hp, hn⟩ := hm.near
    have v := h.preview hp.2 (hn.within hm.mem)
    exact ⟨(h.ready.and hm.mem).mono (fun a => a.1.trial _ a.2),
      v.gauge.all, v.force.all, v.matchesJet.all, robust_of v.gauge v.matchesJet v.thread,
      v.residual⟩
  bc := h.ready.mono fun h p _ => h.gap p
  bottom _ := by simp only [sub_self]; exact AllJetAt.zero

theorem run [WP] : Ev (Run z₀ k 4 (solve z₀ k)) :=
  h.drive.solved (by norm_num)

variable [WP] [Propagation]

theorem couple (hp : InBox 4 p) (hq : Near (𝓝[tube] p) q) :
    Couple b A (solve z₀ k) k.v k₀.v q p :=
  Couple.mk' (h.preview hp.mem hq).matchesJet h.small
    (h.drive.close (by norm_num) (by norm_num) h.run (hq.ev hp.hood))

theorem sees : Sees k₀ (solve z₀ k) k₀.v :=
  fun hp hq => ⟨(h.couple hp hq).left, (h.preview hp.mem hq).thread⟩

end Play

/-! ## The resulting metric

We normalize its extension, so that continuity on the closed tube,
even for derivatives, will give the desired ambient continuity.
-/

def output (z₀ : Shade) (k : Kit) : Tensor :=
  drum.extend (readout k.a (solve z₀ k))

theorem output_eq {k : Kit} (hp : p ∈ tube) :
    output z₀ k p = readout k.a (solve z₀ k) p :=
  drum.collar.extend_eq hp

theorem output_sym (k : Kit) (p : V 4) : (output z₀ k p).IsSymm := by
  let T : Mat 4 4 →ₗ[ℝ] Mat 4 4 := (Matrix.transposeLinearEquiv ..).toLinearMap
  let f := readout k.a (solve z₀ k)
  have e : T ∘ f = f := funext fun p => (isSymm_eta 4).pull (legsField k.a (solve z₀ k) p)
  exact congrFun ((drum.collar.extend_map T f).symm.trans (congrArg _ e)) p

theorem smooth_read {a : V 4 → TAlg} {u : Stream} (ha : Smooth a p) (hu : Smooth u p) :
    Smooth (readout a u) p :=
  have hc : Smooth (legsField a u) p :=
    (smooth_of cd_coframe).comp (f := fun x => (u x, a x)) (hu.prodMk ha)
  (smooth_of cd_compactMetric).comp (f := legsField a u) hc

variable [Seeley.Theory]

theorem output_smooth {k : Kit} (hk : Ready z₀ k) (hu : Run z₀ k 4 (solve z₀ k)) (hp : InBox 4 p) :
    Smooth (output z₀ k) p :=
  drum.collar.smooth_extend_here hp.mem (smooth_read (hk.gauge _ hp.mem) (hu.smooth _ hp))

variable [WP] [Propagation]

theorem Play.output_cost (h : Play z₀ k k₀ b A)
    (hp : InBox 4 p) (hq : Near (𝓝[tube] p) q) :
    AllJetAt b A (output z₀ k - readout k.a k.v) q := by
  have := couple_read (.same (h.preview hp.mem hq).gauge) (h.couple hp hq)
  refine all_on drum.uniqueDiffOn_tube hq.mem_of_within ?_ this.cost ?_
  · filter_upwards [h.ready, h.run, hq.ev hp.hood] with i hk hu hq
    exact (output_smooth hk hu hq).sub (smooth_read (hk.gauge _ hq.mem) (hk.trial _ hq.mem))
  · exact .of_forall (eventually_mem_nhdsWithin.mono fun _ h => congrArg (· - _) (output_eq h))

/-- Comparison of outputs. The second solution is already known to
converge: for example from `Play.sees` (two trials in the asymptotic
problem) or `Run.sees` (second trial fixed). By the extension estimates
we conclude jet closeness even for points slightly outside the ball. -/
theorem Together.outputs (h : Together b A k k' k₀)
    (hk : Ev (Ready z₀ k)) (hu : Ev (Run z₀ k 4 (solve z₀ k)))
    (hu' : Ev (Run z₀ k' 4 (solve z₀ k'))) (h₂ : Sees k₀ (solve z₀ k') u₀)
    (hp : InBox 3 p) (hq : Near (𝓝 p) q) :
    Couple b A (output z₀ k) (output z₀ k') (drum.extend (readout k₀.a u₀)) q p := by
  have hr (y : Hy (V 4)) (hy : Near (𝓝[tube] p) y) :=
    couple_read (h.view (hp.mono (by norm_num)) hy).gauge (h.compare hk hu hu' h₂ hp hy)
  refine ⟨fun n => drum.collar.nearJet_extend_here hp.mem hq fun y hy => (hr y hy).left n,
    fun n => drum.collar.nearJet_extend_here hp.mem hq fun y hy => (hr y hy).right n, ?_⟩
  simp only [output, Drum.extend, ← ExtCollar.extend_sub]
  exact fun n => drum.collar.jetAt_extend_here hp.mem hq fun y hy => (hr y hy).cost n

/-! ## Ordinary continuity, via comparison at all orders -/

theorem tends_output {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → Kit}
    (h₀ : Ready z₀ k₀) (hu : Run z₀ k₀ 4 (solve z₀ k₀))
    (hf : ∀ᶠ i in l, Ready z₀ (f i) ∧ Run z₀ (f i) 4 (solve z₀ (f i)))
    (hc : ∀ i : Hy I, Near l i → ∃ A : Hy ℝ, Together .base A (f i) k₀ k₀)
    (hp : InBox 3 p) :
    TendsCAt ∞ l (fun i => output z₀ (f i)) (output z₀ k₀) p := by
  apply TendsCAt.of_near (output_smooth h₀ hu (hp.mono (by norm_num))).cd
  intro i hi
  obtain ⟨A, ht⟩ := hc i hi
  exact TendsCAt.infty fun n => .of_nearJet fun _ hx =>
    (ht.outputs (hi.ev hf).left (hi.ev hf).right (ev_const.mpr hu) hu.sees hp hx).left n

omit [Seeley.Theory] [WP] [Propagation] in
/-- A way to obtain the rate to use in `tends_output` from the original
family of inputs. -/
theorem diagonal {g : Hy Tensor} {g₀ : Tensor} {K : Set (V 4)} (hc : IsCompact K)
    (hg : ∀ p ∈ K, TendsCAt ∞ uf @g g₀ p) :
    ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[.base] 1 ∧
      ∀ q : Hy (V 4), Ev (q ∈ K) → AllJetAt .base A (g - g₀) q := by
  let r (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let goal : Hy (ℕ → Prop) := fun n => ∀ p ∈ K,
    ContDiffAt ℝ n (g - g₀) p ∧ jnorm n (g - g₀) p ≤ r n
  have h (n : ℕ) : Ev (goal n) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨p, hp, hm⟩ := hc.exists_near hq
    have hk := ((hg p hp).of_le (cast_le_infty n)).nearJet hm
    exact (hk.sub (hk.cd₀.nearJet hm)).cd.and (hk.jnorm_sub.ev (ge_mem_nhds (hr n)))
  obtain ⟨N, hn, he⟩ := overspill goal h
  refine ⟨r N, Ev.of_forall (hr _), Budget.strict_base.mpr (near_zero_iff.mp
    (hn.map tendsto_one_div_add_atTop_nhds_zero_nat)), fun q hq n => ?_⟩
  have hi : JetAt .base N (r N) (g - g₀) q :=
    .of_bound (.refl _) (ev_imp.mp (he.all q) hq)
  exact hi.of_le (near_atTop.mp hn n)

end Solver

/-! ## Radial propagation over PEC solutions -/

private lemma lower_sinc (hp : p ∈ tube) (hm : 0 < χ p) :
    (1/2 : ℝ) ≤ Real.sinc (χ p) := by
  have h : (1/2 : ℝ) ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_le_four])
  rw [Real.sinc_of_ne_zero hm.ne']
  exact h.trans ((le_div_iff₀ hm).mpr (Real.mul_le_sin hm.le hp))

private lemma speed_algebra {c d t S δ : ℝ}
    (hc : 1/2 ≤ c) (ht : 0 ≤ t) (hd : d^2 ≤ S) (hδ : 0 ≤ δ) (hle : δ ≤ 1)
    (h : -(t*t) + S + (c^2 - 1)*(S - d*d) ≤ (δ/8)*(t*t + S)) :
    |d| ≤ (1 + δ)*t := by
  have hx : 0 ≤ c^2 - δ/8 := by
    linarith only [hle, sq_nonneg (c-1/2), hc]
  have hsq : (1-δ/8)*d^2 ≤ (1+δ/8)*t^2 := by
    linarith only [h, mul_nonneg hx (sub_nonneg.mpr hd)]
  refine (sq_le_sq₀ (abs_nonneg d) (by positivity : 0 ≤ (1+δ)*t)).mp ?_
  rw [sq_abs, mul_pow]
  apply le_of_mul_le_mul_left _ (by linarith only [hle] : 0 < 1-δ/8)
  rw [← mul_assoc]
  exact hsq.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hδ, sq_nonneg δ, mul_le_mul_of_nonneg_left hle (sq_nonneg δ)])
    (sq_nonneg t))

/-- Radial speed estimate from sup norm closeness to empty space. -/
theorem radial_speed [Canvas.EmptyAPI] {δ : ℝ} {m : Mat 4 4}
    (hp : p ∈ tube) (hx : 0 < χ p) (hm : Sliced m)
    (hδ : 0 ≤ δ) (hle : δ ≤ 1)
    (herr : ‖m - Canvas.emptyMetric p‖ ≤ δ/128)
    {v : V 4} (hv : (Cone.ofSlice m).causal v) :
    |dir (sp p) ⬝ᵥ sp v| ≤ (1 + δ) * v 0 := by
  obtain ⟨hb, ht⟩ := hm.causal_iff.mp hv
  apply speed_algebra (S := sp v ⬝ᵥ sp v) (lower_sinc hp hx) ht _ hδ hle
  · have h : bil (Canvas.emptyMetric p) v v ≤ |bil (m - Canvas.emptyMetric p) v v| := by
      rw [sub_bil, abs_sub_comm]
      rw [sub_eq_add_neg]
      exact (le_add_of_nonneg_right (neg_nonneg.mpr hb)).trans (le_abs_self _)
    rw [Canvas.EmptyAPI.bil_eq] at h
    refine (h.trans (abs_bil_le ..)).trans ?_
    rw [mul_assoc _ ‖v‖, ← sq, ← tx_dot, tx_sp, ← rad_sq v]
    refine mul_le_mul ?_ ((sq_le_sq₀ (norm_nonneg v) (rad_nonneg v)).mpr (norm_le_rad v))
      (sq_nonneg _) (by positivity)
    rw [Nat.cast_ofNat]
    linarith only [herr]
  · rw [← sq_abs (dir (sp p) ⬝ᵥ sp v), ← rad_sq]
    apply (sq_le_sq₀ (abs_nonneg _) (rad_nonneg _)).mpr
    exact (abs_dotProduct_le ..).trans
      (by rw [rad_dir (rad_pos_iff.mp hx), one_mul])

/-- Radial dependence region for `p`, also including the reflected half. -/
def wedge (β : ℝ) (p : V 4) : Set (V 4) :=
  {q ∈ tube | |χ q - χ p| + β * |q 0| ≤ β * |p 0|}

theorem wedge_self {β : ℝ} (hp : p ∈ tube) : p ∈ wedge β p :=
  ⟨hp, by rw [sub_self, abs_zero, zero_add]⟩

section Wedge

variable {β : ℝ} {q : V 4}

theorem wedge_box (h : q ∈ wedge β p) (hβ : 0 < β) : q ∈ box |p 0| :=
  ⟨le_of_mul_le_mul_left ((le_add_of_nonneg_left (abs_nonneg _)).trans h.2) hβ, h.1⟩

theorem wedge_in (h : q ∈ wedge β p) (hp : InBox t p) (hβ : 0 < β) :
    InBox t q :=
  box_sub (wedge_box h hβ) hp.time

theorem wedge_radius (h : q ∈ wedge β p) (hβ : 0 < β) :
    |χ q - χ p| ≤ β * |p 0| :=
  (le_add_of_nonneg_right (mul_nonneg hβ.le (abs_nonneg _))).trans h.2

theorem wedge_lower (h : q ∈ wedge β p) (hβ : 0 < β) :
    χ p - β * |p 0| ≤ χ q := by
  have hr := wedge_radius h hβ
  rw [abs_sub_comm] at hr
  exact sub_le_comm.mp (le_abs_self _ |>.trans hr)

private theorem compact_wedge (hβ : 0 < β) : IsCompact (wedge β p) :=
  (box_compact _).of_isClosed_subset
    (drum.isClosed_tube.inter
      (isClosed_le ((continuous_radius.sub continuous_const).abs.add
        (continuous_const.mul (continuous_apply _).abs)) continuous_const))
    (fun _ h => wedge_box h hβ)

private theorem rate_radius (hq : 0 < χ q) (v : V 4) :
    fderiv ℝ χ q v = dir (sp q) ⬝ᵥ sp v := by
  change fderiv ℝ (rad ∘ spCLM 3) q v = _
  have hx : spCLM 3 q ≠ 0 := rad_pos_iff.mp hq
  rw [fderiv_comp q (differentiableAt_rad hx) (spCLM 3).differentiableAt,
    ContinuousLinearMap.comp_apply, (spCLM 3).hasFDerivAt.fderiv, fderiv_rad hx]
  rfl

variable {g l : Lor (flat 4)} {a b : ℝ}

/-- Barrier for one flank; `|a|=|b|=1`. -/
private def fence (β R a b : ℝ) : V 4 → ℝ :=
  fun p => b * (χ p - R) + β * (a * tick p)

private theorem fence_time (ha : Arrow p g l a) (R : ℝ) (hb : |b| = 1) (hq : 0 < χ q)
    (hv : ∀ v, g.causal q v → |dir (sp q) ⬝ᵥ sp v| ≤ β * v 0) :
    l.WTimeAt (fence β R a b) q := by
  have hc : ContDiffAt ℝ 1 χ q :=
    (contDiffAt_rad (rad_pos_iff.mp hq)).comp q contDiff_sp.contDiffAt
  refine wTimeAt_of_fderiv
    ((contDiffAt_const.mul (hc.sub contDiffAt_const)).add
      (contDiffAt_const.mul (contDiffAt_const.mul tick.contDiff.contDiffAt))) ?_
  intro v h
  have hs := hv _ (ha.causal h)
  rw [← rate_radius hq, map_smul, smul_eq_mul, abs_mul, ha.unit, one_mul] at hs
  have hd : fderiv ℝ (fence β R a b) q = _ :=
    ((((hc.differentiableAt (by simp)).hasFDerivAt.sub_const R).const_smul b).add
    (((tick.hasFDerivAt (x := q)).const_smul a).const_smul β)).fderiv
  rw [hd]
  change 0 ≤ b * fderiv ℝ χ q v + β * (a • v) 0
  apply neg_le_iff_add_nonneg'.mp
  exact (neg_le_abs _).trans (by rw [abs_mul, hb, one_mul]; exact hs)

private def flank (β : ℝ) (p : V 4) (b : ℝ) : Set (V 4) :=
  {q ∈ tube | b * (χ q - χ p) + β * |q 0| ≤ β * |p 0|}

private theorem split_wedge (β : ℝ) (p : V 4) :
    wedge β p = flank β p 1 ∩ flank β p (-1) := by
  ext q
  simp only [wedge, flank, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul]
  rw [abs_eq_max_neg, ← max_add_add_right, max_le_iff, and_and_and_comm, and_self]

theorem drained_wedge (hp : InBox t p) (hβ : 0 < β)
    (hx : 0 < χ p - β * |p 0|)
    (hv : ∀ q, InBox t q → 0 < χ q → ∀ v, g.causal q v →
      |dir (sp q) ⬝ᵥ sp v| ≤ β * v 0) :
    Drained drum g (wedge β p) := by
  refine drained (compact_wedge hβ) (fun _ h => h.1) ?_
  intro q h l a ha
  have hq := wedge_in h hp hβ
  have hr := hx.trans_le (wedge_lower h hβ)
  have flankDown (b : ℝ) (hb : |b| = 1) (he : q ∈ flank β p b) :
      Down drum l (flank β p b) q := by
    refine down_barrier (f := fence β (χ p) a b) ?_ ?_
    · filter_upwards [hq.hood, continuous_radius.continuousWithinAt.eventually (lt_mem_nhds hr)]
        with y hy hr using fence_time ha _ hb hr (hv y hy hr)
    · filter_upwards [eventually_mem_nhdsWithin, ha.time.filter_mono nhdsWithin_le_nhds]
        with y hy ht hf
      refine ⟨hy, le_trans ?_ he.2⟩
      rw [ht, ha.time.self_of_nhds]
      exact hf
  rw [split_wedge] at h ⊢
  exact (flankDown _ abs_one h.1).inter (flankDown _ (by rw [abs_neg, abs_one]) h.2)

end Wedge

variable {z₀ : Shade} {k : Kit} {δ : ℝ}

def whole (z₀ : Shade) (k : Kit) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝[tube] p, (k.problem z₀).Full (solve z₀ k) 1 q

/-- Standard setting for propagation, after the estimates have been obtained. -/
structure Played (z₀ : Shade) (k : Kit) (δ : ℝ) : Prop where
  ready : Ready z₀ k
  run : Run z₀ k 4 (solve z₀ k)
  thread (p : V 4) : p ∈ tube → Thread ((k.problem z₀).cof k.v p) 0
  nonneg : 0 ≤ δ
  le_one : δ ≤ 1
  close (p : V 4) : InBox 3 p → ‖output z₀ k p - Canvas.emptyMetric p‖ ≤ δ/128

namespace Played

variable (h : Played z₀ k δ)
include h

theorem speed_pos : 0 < 1 + δ :=
  add_pos_of_pos_of_nonneg one_pos h.nonneg

theorem trial_sol (hp : p ∈ tube) (he : (k.problem z₀).resid k.v p = 0) :
    (k.problem z₀).Sol drum k.v p :=
  ⟨(h.ready.nice _ hp).toValid, (h.ready.trial _ hp).cd.of_le (by decide),
    h.thread p hp, he, h.ready.gap p⟩

theorem basic [Seeley.Theory] (hp : InBox 4 p) :
    Canvas.Basic 1 ∞ (output z₀ k) p := by
  have hs := output_smooth h.ready h.run hp
  refine ⟨by norm_num, by decide, le_rfl, by rw [one_mul]; exact hp.mem, hs, ?_⟩
  have hl : Sliced (output z₀ k p) := by
    rw [output_eq hp.mem]
    exact sliced_of_sol (P := k.problem z₀) (h.run.sol _ hp)
  exact hs.continuousAt.tendsto.eventually_sliced hl (Eventually.of_forall (output_sym k))

variable [Propagation]

private theorem agree {K : Set (V 4)} (hk : p ∈ K) (hi : ∀ q ∈ K, InBox 4 q)
    (hd : Drained drum ((k.problem z₀).lor (solve z₀ k)) K)
    (he : ∀ q ∈ K, (k.problem z₀).resid k.v =ᶠ[𝓝[tube] q] 0) :
    output z₀ k p = readout k.a k.v p := by
  have hg := h.run.unique_on hi hd
    (fun q hq => (eventually_mem_nhdsWithin.and (he q hq)).mono fun _ a => h.trial_sol a.1 a.2)
    (fun _ _ => rfl) hk
  rw [output_eq (hi p hk).mem]
  simp only [readout, Problem.metric, Problem.raw, hg.eq_of_nhdsWithin (hi p hk).mem]

theorem agree_box (hs : s < 4) (hp : p ∈ box s)
    (he : ∀ q ∈ box s, (k.problem z₀).resid k.v =ᶠ[𝓝[tube] q] 0) :
    output z₀ k p = readout k.a k.v p :=
  h.agree hp (fun _ h => box_sub h hs) (drained_box hs h.run.sol) he

variable [Canvas.EmptyAPI] (hp : InBox 3 p) (hx : 0 < χ p - (1 + δ) * |p 0|)

include hp hx

omit [Propagation] in
theorem drains :
    Drained drum ((k.problem z₀).lor (solve z₀ k)) (wedge (1 + δ) p) := by
  apply drained_wedge hp h.speed_pos hx
  intro q hq hr v hv
  have hc := h.close q hq
  rw [output_eq hq.mem] at hc
  exact radial_speed hq.mem hr (sliced_of_sol (h.run.sol q (hq.mono (by norm_num))))
    h.nonneg h.le_one hc hv

theorem agree_wedge
    (he : ∀ q ∈ wedge (1 + δ) p, (k.problem z₀).resid k.v =ᶠ[𝓝[tube] q] 0) :
    output z₀ k p = readout k.a k.v p :=
  h.agree (wedge_self hp.mem)
    (fun _ hq => (wedge_in hq hp h.speed_pos).mono (by norm_num))
    (h.drains hp hx) he

/-- Recover full equations if the dependence region avoids forces and
constraints hold at its foot. -/
theorem recover
    (hf : ∀ q ∈ wedge (1 + δ) p, k.force =ᶠ[𝓝[tube] q] 0)
    (hb : ∀ x, tx 0 x ∈ wedge (1 + δ) p →
      ∀ᶠ y in 𝓝[drum.base] x, (k.problem z₀).Initial (slice k.v) 1 y) :
    whole z₀ k p := by
  refine Propagation.full (b := slice k.v) rfl one_ne_zero (h.drains hp hx).toEmpty
    ?_ ?_ (fun _ h => h.elim) p (wedge_self hp.mem)
  · intro q hq
    filter_upwards [(wedge_in hq hp h.speed_pos).hood, hf q hq] with q hq hf
    exact ⟨h.run.sol q (hq.mono (by norm_num)), hf⟩
  · intro x hx
    filter_upwards [eventually_mem_nhdsWithin, hb x hx] with y hy hi
    exact ⟨(h.ready.edge hy).cd.of_le (by decide), h.run.bottom y hy, hi⟩

end Played

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Spool
