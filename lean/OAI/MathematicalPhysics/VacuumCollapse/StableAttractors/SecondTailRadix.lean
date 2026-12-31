module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BookAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ScrollEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailBelowStage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Mock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Graft.SecondTailGraft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop.SecondTailLoopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Petal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailPulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Stem.SecondTailRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailSettle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailSmoothAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailRepairAPI

/-!
# Radix plots

Internal to tail finish.
Start with a prepared mock. Keep its pose throughout. Aligned
coordinates, metric in AT (aligned components) unless specified AL
(lab components composed with the chart). Plot parameter `y`; take
joint jets at `y = 0`, usually to first order in y (mask `once`).
See `Ribbon`, `Petal` for helpers.

* `Plan`: explicit new slots, profile, trimmed regular background
  `B` and its precise cusp `T`; adjusted mock metric `B + T + H`.
  Make this adjustment (`glue`) bump-local to the tail.
* Establish estimates for the background play, in particular for
  later use in `Loop` (`loop_data`).
* `H_pre`: the remainder `H` has **extra** order (above cusp order)
  in the strip, modulo negligible errors. Its slow part is precisely
  the gap estimated by `Settle`; quick part is precisely the flash
  estimated by `Pulse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section
namespace Focus.Stem

private def bandageBump : ContDiffBump (0 : X 3) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

public def bandage : X 3 → ℝ := bandageBump

@[expose] public section
open scoped Dominance EvRW Source.Config

open Set Filter Topology ER Wedge Tail Aug Petal Cyl Veil Gauge
open Function (uncurry)
open scoped Accelerate

variable {c : Source.Config} {j : Job c} {v : j.Venue}
variable {pin : Bool} {n : ℕ} {K L : Scale}

/-- A finish request (assumptions in `Good`). `pin` for primal /
pinning derivative; otherwise probe (primitive order `n`). -/
structure Plan (v : j.Venue) (pin : Bool) (n : ℕ) (k : ℝ) where
  u : Harp j
  r : Target
  m : Mock c

/-- Cutoff at depth r. -/
def cover (D : Drum) (r : ℝ) (x : Pt) :=
  bandage (dil D.b r⁻¹ (D.rel x))

namespace Plan

variable {k : ℝ} (d : Plan v pin n k)

abbrev s := d.m.scroll

/-- Trimmed evaluation of the regular parts, from `Settle`. -/
abbrev bend (y : ℝ) := d.s.flat j (a k, y)
abbrev bump (y : ℝ) := d.s.bump j (a k, y)
abbrev raw (y : ℝ) := d.m.play j k y

/-- Metric amendment. -/
def glue (y : ℝ) : TenF := fun x => cover j.D k⁻¹ x • d.bump y x

def impulse := Pulse.msg v k n d.u d.s

/-- Background metric = untrimmed regular part + `glue`. -/
def B (y : ℝ) : TenF :=
  (d.bend y).metric + (d.glue y - d.bump y)

lemma B_floor (y : ℝ) :
    d.B y = (d.s.floor j (a k, y)).metric + d.glue y := by
  unfold B bend bump Scroll.bump
  abel

/-- Complete any AT metric plot by our common slots and profile. -/
def frame (f : ℝ → TenF) (y : ℝ) : Chord c :=
  (f y, (d.bend y).slots, (d.bend 0).profile + (if pin then (1 : ℝ) else y) • d.impulse)

abbrev play (f : ℝ → TenF) (y : ℝ) := (d.frame f y).play j

/-- In AL. -/
def al (f : ℝ → TenF) (y : ℝ) := (d.play f y).G

/-- Framed background. -/
abbrev b := d.frame d.B

abbrev T (y : ℝ) := (d.b y).cusp j

/-- Remainder above amended regular part + cusp. -/
def H := d.m.metric + d.glue - d.B - d.T

/-- Base remainder, for quiet requests only. -/
def rock : TenF :=
  if pin then 0 else j.base.pull - d.B 0 - d.T 0

abbrev lab (y : ℝ) := (d.b y).play j

abbrev pose (y : ℝ) := (d.lab y).pose

end Plan

variable (K) in
structure Good (d : ℋ (Plan v pin n K.val)) : Prop where
  ground : Ground j
  venue : v.Sound
  order : 1 ≤ j.order
  harp : ∃ a : ℝ, 0 ≤ a ∧ a < j.w / 8 ∧ Harp.OK j K a d.u
  target : Admissible j K d.r
  source : Mock.Prepared v K pin d.u d.r d.m
  silent : pin = false → Ev (d.r = Target.zero)
  same : pin = false → Ev (EqOn (d.m.metric 0) j.base.pull j.arena)
  only : pin = false → Ev (∀ z : Tick, z ≠ 0 → d.s.chord z = 0)

/-! ### Estimate conversions -/

section

variable {E I F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℋ (E → F)} {x : ℋ E} {z : ℋ F} {r s : ℋ ℝ} {b : ℋ (I → ℝ)}
  {P : Mask I} {k : ℕ∞}

/-- Pass to a much larger world. -/
abbrev Bigger (L K : Scale) := L.Bd 0 K.val

lemma larger (K : Scale) : ∃ L, Bigger L K := by
  obtain ⟨L, h, -⟩ := K.exists_bigger (fun _ => True) (Sat.const _) (fun _ _ => trivial)
  exact ⟨L, h⟩

theorem costless (hl : Bigger L K) : L.g.Dom K.val 1 :=
  Scale.Bd.zero_iff.mp hl

omit [NormedSpace ℝ F] in
theorem stable (hl : Bigger L K) (hz : K.g.Dom z s) : L.g.Dom z s := by
  have h := (show ∀ ε : ℝ, 0 < ε → Ev (‖z‖ ≤ K.val ^ ε * |s|) from hz) 1 zero_lt_one
  dominance only [hl, h]

theorem free (hl : Bigger L K) (hr : K.Modt r) : L.g.Dom r 1 :=
  Scale.Bd.zero_iff.mp (hr.boost hl)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.fatten (hf : K.g.Sym k f x b s P) (hl : Bigger L K) :
    L.g.Sym k f x b s P :=
  ⟨hf.uc, fun _ hw hm => stable hl (hf.bound _ hw hm)⟩

end

/-! ### Cutoffs -/

section
variable {D : Drum}

lemma cover_cont (D : Drum) (r : ℝ) (x : Pt) :
    ContinuousAt (fun y => dil D.b r⁻¹ (D.rel y)) x :=
  (dil_reg _ _ _).continuousAt.comp D.rel_reg.continuous.continuousAt

lemma cover_small {r : ℝ} {x : Pt} (hx : ‖dil D.b r⁻¹ (D.rel x)‖ < 1) :
    cover D r =ᶠ[𝓝 x] 1 := by
  exact (bandageBump.eventuallyEq_one_of_mem_ball (by
    rwa [Metric.mem_ball, dist_zero_right])).comp_tendsto (cover_cont D r x)

lemma cover_axis (D : Drum) (r t : ℝ) :
    cover D r =ᶠ[𝓝 (X.cons t D.o)] 1 :=
  cover_small (by simp [Drum.rel])

lemma cover_large {r : ℝ} {x : Pt} (hx : 2 < ‖dil D.b r⁻¹ (D.rel x)‖) :
    cover D r =ᶠ[𝓝 x] 0 := by
  have h : dil D.b r⁻¹ (D.rel x) ∉ tsupport bandageBump := by
    rw [bandageBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
    exact not_le.mpr hx
  exact (notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto (cover_cont D r x)

variable {x : ℋ Pt} {r : ℋ ℝ}

def Touch (D : Drum) (r : ℋ ℝ) (x : ℋ Pt) :=
  ordinary.Dom (dil D.b r⁻¹ (D.rel x)) 1

lemma blank (ht : ¬ Touch D r x) : Ev (cover D r =ᶠ[𝓝 x] 0) := by
  unfold Touch at ht
  have : Ev (2 < ‖dil D.b r⁻¹ (D.rel x)‖) := by dominance only [ht]
  exact this.mono cover_large

lemma Touch.size (ht : Touch j.D r x) (hg : Ground j) (hr : Ev (0 < r)) :
    ordinary.Dom (j.D.ρ x) r := by
  obtain ⟨z, h⟩ := Dom.exists_cv ht
  have t := (h.post (f := X.tail) (by fun_prop)).post
    (weights hg).rho_reg.continuous.continuousAt
  have hq : ordinary.Dom (r⁻¹ * j.D.ρ x) 1 := t.dom.congr (hr.mono fun hp => by
    rw [tail_dil, (weights hg).rho_adil (inv_nonneg.mpr hp.le)]; rfl)
  dominance only [hr, hq]

lemma Touch.close (ht : Touch j.D r x) (hg : Ground j) (hr : Ev (0 < r))
    (hc : Cv r 0) : near x := by
  have w (i) := ((weights hg).wt_mem i).1
  have h : Cv (j.D.rel x) 0 := by
    obtain ⟨z, h⟩ := Dom.exists_cv ht
    refine tendsto_pi_nhds.mpr fun i => ?_
    have e := (hc.rpow_const (Or.inr (w i).le)).mul (tendsto_pi_nhds.mp h i)
    rw [Real.zero_rpow (w i).ne', zero_mul] at e
    apply Cv.congr_ev e
    evt [hr] with hp
    exact congrFun (dil_dil_inv (b := j.D.b) (x := j.D.rel x) hp) i
  simpa [Drum.rel, hg.deck.sound.center] using h.add (cv_const (a := j.D.o))

lemma cover_bound (hr : Ev (0 < r)) {b : ℋ (Unit ⊕ Fin 4 → ℝ)}
    (hb : Touch D r x →
      ∀ i, ordinary.Dom ((r⁻¹)^wt D.b i) (b (.inr i.succ))) :
    ordinary.Sym ⊤ (fun z : ℝ × Pt => cover D r z.2) (0, x) b 1 := by
  by_cases ht : Touch D r x
  · refine Sym.smooth (f := fun z : ℝ × Pt => dil D.b r⁻¹ (D.rel z.2)) ?_
      (g := bandage) (fun _ _ => bandageBump.contDiffAt) (safe_all ht)
    refine Sym.pi (fun i => ?_)
    have hi := Dom.clm ht (.proj i)
    let s : ℋ ℝ := r ^ wt D.b i
    have hg : ordinary.Drift ⊤ (fun z : ℝ × Pt => z.2 i.succ - D.o i)
        (0, x) b s := by
      refine (Drift.coord_self (E := ℝ × Pt) (Sum.inr i.succ) ?_).sub (.const _)
      change ordinary.Dom (1 : ℋ ℝ) (r ^ wt D.b i * b (Sum.inr i.succ))
      dominance only [hb ht i, hr]
    have hs : ordinary.Dom (x i.succ - D.o i) s := by
      change ordinary.Dom ((r⁻¹)^wt D.b i * (x i.succ - D.o i)) 1 at hi
      dominance +zeta only [hi, hr]
    exact ((Sym.const Dom.refl).mul (hg.sym hs)).mono (by dominance +zeta only [hr])
  · refine (Sym.fixed (0 : ℝ)).congr ?_
    evt [blank ht] with e
    exact e.comp_tendsto continuousAt_snd

lemma Point.cover_bit (p : Point j x) (hs : strip j x) (hr : Ev (0 < r)) :
    ordinary.Sym ⊤ (fun z : ℝ × Pt => cover j.D r z.2) (0, x) (fees j x) 1 := by
  apply cover_bound hr
  intro ht i
  have d := ht.size p.ground hr
  evrw [← Point.rho hs] at d
  refine Dom.congr_right (a := (j.ρ x)^(-wt j.D.b i)) ?_ ?_
  · dominance only [hr, p.pos, d, ((weights p.ground).wt_mem i).1]
  · evt [Point.rho hs, Point.cost hs] with h e
    simp [fees, e, h, Drum.cost]

lemma Point.cover_hidden (p : Point j x) (hs : strip j x) (hr : Ev (0 < r))
    (hd : ¬ ordinary.Dom r (j.ρ x)) : Ev (cover j.D r =ᶠ[𝓝 x] 1) := by
  have ha : Cv (dil j.D.b r⁻¹ (j.D.rel x)) 0 := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    change Cv ((r⁻¹)^wt j.D.b i * j.D.rel x i) 0
    rw [cv_zero_iff]
    dominance only [hr, hd, p.pos, p.coord hs i, ((weights p.ground).wt_mem i).1]
  apply Ev.mono _ cover_small
  exact ha.norm (gt_mem_nhds (by simp))

end

/-! ### Sizes; geometry helpers -/

variable {x : ℋ Pt} [c.Ready] {d : ℋ (Plan v pin n K.val)}
local notation "k" => K.val
scoped notation "once" => Mask.left (Mask.limit 1)

section
variable (hg : Ground j)
include hg

lemma scale_good : Source.Good c j.root.v := hg.deck.good.source

lemma m_size : (c.r : ℝ) - 2 ≤ j.m ∧ j.m ≤ c.r + 2 := by
  have h := (scale_good hg).m_bounds
  have hs : |j.root.v.s - (c.r + 1/2)| < 1/10 := hg.deck.good.geometry.rates
  constructor
  · apply le_trans _ h.1
    linarith only [(abs_lt.mp hs).1]
  · apply le_trans h.2
    linarith only [(abs_lt.mp hs).2]

lemma low_ok : (Graft.cuspLow c : ℝ) + 1 ≤ j.m := by
  have : (Graft.cuspLow c : ℝ) + 3 ≤ c.r := by budget c [] [Graft.cuspLow]
  linarith only [this, (m_size hg).1]

lemma gain : j.m + Loop.bonus c + 1000000 ≤ Tail.order c := by
  unfold Tail.order Loop.bonus
  linarith only [(scale_good hg).deep_α, (scale_good hg).α_small, (m_size hg).2]

omit hg [c.Ready] in
lemma margin : 0 < Loop.bonus c := div_pos c.α_pos (by norm_num)

omit [c.Ready] in
lemma tidy (G : Gauge) : Tidy G j.D := (Tidy.const _ hg.deck.nest.sturdy.choose_spec)

lemma base_regular (x : ℋ Pt) :
    ordinary.Sym ⊤ (j.chord.under j).metric x 1 1 :=
  hg.deck.pull.smooth.sym_regPart (tidy hg _) (Ev.all Past.univ)
    (Envelope.one _ (le_refl 0) _) x (Ev.all trivial)

lemma base_slots (t : ℋ ℝ) :
    ordinary.Sym ⊤ j.base.slots t 1 1 :=
  (hg.deck.clear ordinary).slots t

end

omit [c.Ready] in
lemma drift (j : Job c) (K : Scale) : ¬ K.g.Dom (1 : ℋ ℝ) (j.drift K.val) := by
  unfold Job.drift Focus.a
  dominance only

omit [c.Ready] in
lemma drift_lo (j : Job c) (K : Scale) :
    ∃ p : ℝ, K.g.Dom (K.val ^ p) (j.drift K.val) := by
  unfold Job.drift Focus.a
  exact ⟨-(j.order+1 : ℝ)/4, by dominance only⟩

omit [c.Ready] in
lemma axis_dense (hg : Ground j) (t : ℝ) :
    X.cons t focus ∈ closure (interior (below j)) := by
  rw [← hg.deck.sound.center]
  apply below_dense hg (band_cove hg (hg.deck.sound.axis_mem_strip t))
  simp [Drum.lo]

omit [c.Ready] in
lemma local_below (hg : Ground j) {x : ℋ Pt} (hc : near x) (hx : Ev (x ∈ below j)) :
    Ev (x ∈ closure (interior (below j))) := by
  evt [near_cove hg hc, hx] with hc hx
  exact below_dense hg (interior_subset hc) hx.2

lemma thick_pair {x : Pt} {s : Set Pt} (h : x ∈ closure (interior s)) :
    ((0 : ℝ), x) ∈ closure (interior (univ ×ˢ s)) := by
  rw [interior_prod_eq, closure_prod_eq]
  simpa

lemma at_time (x : Pt) :
    Tendsto (fun z : ℝ × Pt => (z.1, z.2 0)) (𝓝 (0, x)) (𝓝 (0, x 0)) := by
  change ContinuousAt _ _
  fun_prop

lemma small_amp (K : Scale) : Ev (‖(a K.val, (0 : ℝ))‖ ≤ 1) := by
  evt []
  simpa [Prod.norm_def, Focus.a, abs_of_nonneg (Real.rpow_nonneg K.pos.le _)] using
    Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (show -(1/4 : ℝ) ≤ 0 by norm_num)

/-! ### Background estimates -/

/-- Passing the velocity test and matching the reference axis. -/
structure Match (t : ℝ) (ref p : Play c) : Prop where
  value : p.G (X.cons t focus) = ref.G (X.cons t focus)
  jet : tape 1 p.g (p.ray t) = tape 1 ref.g (ref.ray t)
  velocity : HasDerivAt p.slots (p.velocity t) t

lemma match_of (hg : Ground j) {t : ℝ} (p q : Chord c)
    (hs : q.slots = p.slots)
    (hp : CAt c.arity (p.play j).pose t)
    (hv : ((p.play j).pose t).Valid)
    (ht : (p.play j).G (X.cons t focus) ∈ Timed)
    (law : HasDerivAt (p.play j).slots ((p.play j).velocity t) t)
    (hc : CAt c.arity (p.play j).G (X.cons t focus))
    (hc' : CAt c.arity (q.play j).G (X.cons t focus))
    (he : X.cons t focus ∈ closure (interior {x | p.metric x = q.metric x})) :
    Match t (p.play j) (q.play j) := by
  obtain ⟨f, s, m⟩ := q
  change s = _ at hs
  subst s
  let q : Chord c := (f, p.slots, m)
  have h : ContinuousAt (fun x : Pt => (p.play j).pose (x 0)) (X.cons t focus) :=
    hp.continuousAt.comp (f := fun x : Pt => x 0) (x := X.cons t focus)
      (continuous_apply _).continuousAt
  have ea : JEq (X.cons t focus) c.arity (p.play j).G (q.play j).G := by
    refine JEq.of_closure hc hc' (thick_nhds he ?_)
    filter_upwards [h.eventually hv.eventually] with x valid eq
    exact (playG valid).trans ((congrArg _ eq).trans (playG (b := q) (j := j) valid).symm)
  have e := lab_transfer (q := p.play j) (q' := q.play j) hp hv rfl ea
  have step : (p.play j).velocity t = (q.play j).velocity t := velocity hg hv ht e
  exact ⟨ea.value.symm, e.symm.tape (by budget c []), step ▸ law⟩

namespace Good
variable (g : Good K d)
include g

omit [c.Ready] in
lemma packed : Scroll.Packed v K d.s := g.source.packed

lemma settle : Scroll.Settled j K pin d.s :=
  (show Scroll.Placid j v K pin d.s from
    ⟨g.packed, g.source.rhythm, g.source.trench, g.source.quiet⟩).settled g.ground

omit [c.Ready] in
lemma input : Pulse.Input v K pin d.u d.s :=
  ⟨g.harp, g.packed, g.source.rhythm, g.source.inc⟩

lemma fire : Pulse.Regular j v K d.impulse :=
  g.input.regular g.ground g.venue g.order _

lemma glue_neg (x : ℋ Pt) (N : ℝ) :
    K.g.Sym ⊤ (uncurry d.glue) (0, x) 1 (k^N) once := by
  let b : ℋ (Unit ⊕ Fin 4 → ℝ) := fun _ => k
  have hp : Ev (0 < k⁻¹) := Ev.all (inv_pos.mpr K.pos)
  have c := cover_bound (D := j.D) (x := x) hp (b := b) (by
    intro _ i
    dsimp [b]
    dominance only [((weights g.ground).wt_mem i).2])
  refine Sym.absorb_one (b := b) (fun p => ?_) (fun i => by dsimp [b]; dominance only) N
  simpa only [one_mul] using!
    ((c.of_ordinary.mask le_top).smul ((g.settle.change x p).cost (fun i => by
      change K.g.Dom (1 : ℋ ℝ) k
      dominance only)))

lemma B_joint (x : ℋ Pt) :
    K.g.Sym ⊤ (uncurry d.B) (0, x) 1 1 once := by
  have s := g.settle
  exact ((s.metric x).mask le_top).add
    (((g.glue_neg x 0).sub (s.change x 0)).mono (by dominance only))

lemma B_drift (x : ℋ Pt) :
    K.g.Sym ⊤ (d.B 0 - (j.chord.under j).metric) x 1 (j.drift k) := by
  have s := g.settle
  obtain ⟨p, h⟩ := drift_lo j K
  have hg := slice (((g.glue_neg x p).sub (s.change x p)).mono h)
  apply ((s.metric_drift x).add hg).congr
  evt []
  filter_upwards with y
  simp only [Plan.B, Plan.bump, Plan.bend, uncurry, Chord.metric, Pi.add_apply, Pi.sub_apply]
  abel

lemma B_slice (x : ℋ Pt) : ordinary.Sym ⊤ (d.B 0) x 1 1 := by
  have h := ((g.B_drift x).bank (drift j K)).add (base_regular g.ground x)
  simpa only [Pi.sub_apply, sub_add_cancel] using h

lemma slots_joint (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (d.b z.1).slots z.2) (0, t) 1 1 := g.settle.slots _

lemma slots_slice (t : ℋ ℝ) : ordinary.Sym ⊤ (d.b 0).slots t 1 1 := by
  have h := ((g.settle.slot_drift t).bank (drift j K)).add (base_slots g.ground t)
  simpa only [Pi.sub_apply, sub_add_cancel] using! h

lemma slot_close (t : ℋ ℝ) : Cv ((d.b 0).slots t - j.base.slots t) 0 := by
  have h : K.g.Dom ((d.b 0).slots t - j.base.slots t) (j.drift k) :=
    (g.settle.slot_drift t).val
  rw [cv_zero_iff]
  dominance only [h, drift j K]

lemma bend_safe (t : ℋ ℝ) :
    ordinary.Safe {z | Temporal (unpack z.1) ∧ z.2.pose.Valid}
      (Pulse.input j (d.bend 0) t) :=
  g.settle.path.safe t (a k) (Ev.all (by
    intro
    exact le_of_eq (abs_of_nonneg (Real.rpow_nonneg K.pos.le _))))

lemma pose (t : ℋ ℝ) : ordinary.Safe {z | Source.Pose.Valid z} (d.pose 0 t) :=
  (g.bend_safe t).map (f := fun z => z.2.1.1) (by fun_prop) (fun _ => And.right)

lemma ride (t : ℋ ℝ) {P : Mask Unit} : Ride K.g 0 P d.pose t :=
  Ride.slots ((g.slots_joint t).mask le_top) (g.pose t)

lemma AL (x : ℋ Pt) :
    K.g.Sym ⊤ (fun z => (d.lab z.1).G z.2) (0, x) 1 1 once :=
  (g.ride _).metric (j := j) (g.B_joint x)

/-- Axis test. Any plot with these same slots whose metric agrees
below with `B` passes the velocity test (around the primal), and has
the same ray jets as the trim `bend`. We use this twice: for `B`
itself and for the finished metric. -/
lemma axis {f : ℋ (ℝ → TenF)} (t : ℋ ℝ)
    (hb : Ev (∀ y, EqOn (f y) (d.B y) (below j)))
    (hc : Ev (CAt c.arity (uncurry (d.al f)) (0, X.cons t focus))) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      Match z.2 ((d.bend z.1).play j) (d.play f z.1)) := by
  let w : ℋ Pt := X.cons t focus
  have ride := g.ride t (P := ⊤)
  have al := Ride.metric (b := d.bend) (j := j) ride ((g.settle.metric w).mask le_top)
  evt [hb, g.settle.velocity t, hc, ride.sym.uc c.arity le_top, al.uc c.arity le_top]
    with hb law hc pose al
  have ct : ContinuousAt (fun z : ℝ × ℝ => (z.1, X.cons z.2 focus)) (0, t) :=
    by fun_prop
  filter_upwards [law, pose.ev_nat, ct.eventually hc.ev_nat, ct.eventually al.ev_nat]
    with z hz hp hf hg
  refine match_of g.ground _ (d.frame f z.1) rfl (slice_c hp) hz.1 hz.2.1 hz.2.2
    (slice_c hg) (slice_c hf) (thick_nhds (axis_dense g.ground z.2) ?_)
  have h := cover_axis j.D k⁻¹ z.2
  rw [g.ground.deck.sound.center] at h
  filter_upwards [h] with x cover hx
  change _ = f z.1 x
  simp [hb _ hx, Plan.B, Plan.glue, cover]

lemma ray (t : ℋ ℝ) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
      Match z.2 ((d.bend z.1).play j) (d.lab z.1)) :=
  g.axis t (Ev.all fun _ _ _ => rfl)
    ((g.AL _).uc _ le_top)

lemma temporal (t : ℋ ℝ) :
    ordinary.Safe Timed ((d.lab 0).G (X.cons t focus)) := by
  have h := (g.bend_safe t).map (t := Timed) continuous_fst.continuousOn
    (fun _ => And.left)
  exact h.congr ((g.ray t).mono fun h => h.self_of_nhds.value.symm)

/-! Profile increase and full affine plot. -/

/-- Pre-pulse profile is constant in y. -/
lemma bend_steady :
    Ev (∀ y, (d.bend y).profile = (d.bend 0).profile) := by
  have zero : Ev (∀ t : Tick, t.δ = true → d.s.profile t = 0) := by
    by_cases hp : pin = false
    · evt [g.only hp] with h
      intro t ht
      exact congrArg Chord.profile (h t (by intro e; subst t; cases ht))
    · evt [g.source.rhythm] with h
      intro t ht
      have := h.chord t
      rw [ite_eq_left (by simp [hp, ht])] at this
      exact this.profile
  have prof : Ev (∀ y, (d.bend y).profile = (d.s.plot (a k, y)).profile) :=
    Ev.forall_iff.mpr g.settle.profile
  evt [prof, zero] with e h
  intro y
  rw [e, e]
  refine finsum_congr fun t => ?_
  cases ht : t.δ
  · simp [Tick.mono, ht]
  · simp [h t ht]

omit g [c.Ready] in
lemma fire_sym (hl : Bigger L K) {μ : ℋ Source.Profile} (h : Pulse.Regular j v K μ)
    (x : ℋ (X 3)) : L.g.Sym ⊤ μ x 1 1 :=
  (((h.sym x).fatten hl).cost (fun _ => costless hl)).mono (by
    unfold Focus.a; dominance only [Ev.all K.one_lt])

lemma impulse_sym (hl : Bigger L K) (x : ℋ (X 3)) :
    L.g.Sym ⊤ d.impulse x 1 1 := fire_sym hl g.fire x

lemma bend_sym (x : ℋ (X 3)) :
    K.g.Sym ⊤ (d.bend 0).profile x 1 1 := by
  have t := slice ((g.packed.profile_est (small_amp K) x).mask (m' := (Mask.limit 1).left) le_top)
  evrw [g.settle.profile 0]
  exact t

lemma profile_joint (hl : Bigger L K) (x : ℋ (X 3)) :
    L.g.Sym ⊤ (fun z => (d.b z.1).profile z.2) (0, x) 1 1 := by
  have he : L.g.Sym ⊤ (fun z : ℝ × X 3 => if pin then 1 else z.1) (0, x) 1 1 := by
    cases pin
    · exact (drift_linear (x := ((0 : ℝ), x)) (.fst ℝ ℝ (X 3))).sym Dom.zero
    · exact Sym.fixed _
  have hi : L.g.Sym ⊤ (fun z : ℝ × X 3 => d.impulse z.2) (0, x) 1 1 :=
    Petal.lift (g.impulse_sym hl x) _ ⊤
  have hz : L.g.Sym ⊤ (fun z : ℝ × X 3 => (d.bend 0).profile z.2) (0, x) 1 1 :=
    Petal.lift ((g.bend_sym x).fatten hl) _ ⊤
  exact hz.add ((he.smul hi).mono (by dominance only))

lemma bend_valid :
    Ev (∀ y, Source.Valid (d.bend y).profile ∧ tsupport (d.bend y).profile ⊆ j.box) := by
  have ht : Ev (∀ t, tsupport (d.s.profile t) ⊆ j.box) :=
    Ev.forall_iff.mpr fun t => (g.packed.chord t).now.support
  refine Ev.forall_iff.mpr fun y => ?_
  evt [ht, g.packed.neat, g.settle.profile y] with ht hn hp
  rw [hp]
  have hs : tsupport (Book.eval (a k, y) d.s.profile) ⊆ j.box := by
    apply closure_minimal _ g.venue.compact.isClosed
    intro x hx
    by_contra h
    have e (t) : d.s.profile t x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun a => h (ht t a))
    apply hx
    rw [Book.eval_apply hn.profile]
    simp [Book.eval, e]
  exact ⟨.mk' ⟨g.venue.compact, fun x hx => (g.venue.packed x hx).1⟩
    (fun x => slice_c (hn.profile_c _ x)) hs, hs⟩

omit [c.Ready] in
lemma boxed {μ : ℋ Source.Profile} (h : Pulse.Regular j v K μ) :
    Ev (tsupport μ ⊆ j.box) :=
  h.support.mono fun s => s.trans (iUnion_subset fun i => (g.venue.patch i).trans interior_subset)

lemma envelope :
    Ev (COn ⊤ (fun z : ℝ × X 3 => (d.b z.1).profile z.2) univ ∧
      ∀ y, tsupport (d.b y).profile ⊆ j.box) := by
  evt [g.bend_valid, g.fire.valid, g.boxed g.fire] with hp hf hi
  have hb := (hp 0).1.smooth
  constructor
  · intro z _
    exact ((hb _ trivial).chain contDiffAt_snd).add
      (ContDiffAt.smul (f := fun z => if pin then 1 else z.1) (by split <;> fun_prop)
        ((hf.smooth _ trivial).chain contDiffAt_snd))
  · intro y
    exact (tsupport_add _ _).trans
      (union_subset (hp 0).2
        ((tsupport_smul_subset_right (fun _ => if pin then 1 else y) _).trans hi))

lemma loop_data (hl : Bigger L K) : Loop.LoopData j L d.b where
  metric x _ := (g.B_joint x).fatten hl
  metric_slice x _ := g.B_slice x
  slots t := ((g.slots_joint t).fatten hl).mask le_top
  slots_slice t := g.slots_slice t
  pose t := g.pose t
  temporal t := g.temporal t
  velocity t := (g.ray t).mono fun h => h.mono fun _ => Match.velocity
  profile y := (g.profile_joint hl y).mask le_top
  box := g.envelope.mono fun h => Eventually.of_forall h.2
  track t := by
    have h := g.settle.track t
    refine ⟨g.slot_close t, h.1.congr_ev ?_, h.2⟩
    evt [g.ray t] with e
    exact congrArg (· - _) e.self_of_nhds.jet.symm

/-! ### Cusp: global low orders and full arena estimates -/

lemma axis_metric (t : ℋ ℝ) :
    K.g.Sym ⊤ (fun z => (d.lab z.1).G (X.cons z.2 focus)) (0, t) 1 1 once :=
  Petal.fiber (g := fun z => X.cons z.2 focus)
    (g.AL _)
    ((((drift_linear (.snd ℝ ℝ ℝ)).prodMk (.const focus)).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap).fits_one)

lemma cusp_low (hl : Bigger L K) (x : ℋ Pt) :
    L.g.Sym (Graft.cuspLow c) (fun z => (d.lab z.1).cusp z.2) (0, x) 1 1 once := by
  have hs := (g.ground.stage L.g).level
  have hd : L.g.Drift (Graft.cuspLow c) (fun z : ℝ × Pt => z.2) (0, x) 1 1 once :=
    drift_linear (.snd ℝ ℝ Pt)
  refine Source.sym_cusp (P := ℝ × Pt)
    (t := fun z => z.2 0) (x := fun z => X.tail z.2)
    (g := fun z => (d.lab z.1).G (X.cons (z.2 0) focus))
    (s := fun z => (d.lab z.1).slots (z.2 0))
    (φ := fun z _ => (d.b z.1).profile)
    (v := fun _ => j.root.v)
    zero_lt_one hs (Ev.all (low_ok g.ground)) (safer (g.pose _)) (safer (g.temporal _)) ?_
    (g.envelope.mono fun h => Eventually.of_forall (fun z _ => h.2 z.1))
    (Petal.fiber (((g.axis_metric _).fatten hl).lower le_top) (hd.apply 0).fits_one)
    (Petal.fiber ((((g.slots_joint _).fatten hl).mask le_top).lower le_top) (hd.apply 0).fits_one)
    (Sym.fixed _) (hd.apply 0) (hd.clm (X.tailL 3)) ?_
  · evt [hs.tight, g.envelope] with ht h
    refine ⟨by simp, ⟨j.box, ht, Eventually.of_forall (fun _ _ => h.2 _)⟩, fun _ _ => ?_⟩
    -- Keep the chord plot abstract here (cheaper defeq).
    generalize d.b = b at h ⊢
    exact CAt.chain ((h.1 _ trivial).lower le_top)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  · intro _ y
    refine Sym.cost (c := 1) ?_ (fun i => by cases i <;> exact Dom.refl)
    exact Sym.comp (f := fun z : (ℝ × Pt) × X 3 => (z.1.1, z.2)) (x := ((0, x), y))
      ((g.profile_joint hl y).lower le_top)
      ((drift_linear (((ContinuousLinearMap.fst ℝ ℝ Pt).comp (.fst ℝ _ _)).prod
        (.snd ℝ _ (X 3)))).fits_one)

lemma cusp_high (hl : Bigger L K) (p : Point j x) :
    L.g.Sym ⊤ (fun z => (d.lab z.1).cusp z.2) (0, x)
      (fees j x) (j.ρ x ^ j.m) once := by
  exact p.cusp_lab (f := d.b) (safer (g.pose _)) (safer (g.temporal _))
    ((g.axis_metric _).fatten hl) (((g.slots_joint _).fatten hl).mask le_top)
    (g.envelope.mono And.right) (fun _ => (g.profile_joint hl _).mask le_top)

lemma T_high (hl : Bigger L K) (p : Point j x) :
    Loop.High j L x d.T j.m := by
  have t := Petal.carry (g.cusp_high hl p)
    (((g.ride (x 0) (P := Mask.limit 1)).jac_phi.fatten hl).cost p.one)
  simpa only [pullSym_apply] using! t

lemma T_low (hl : Bigger L K) (x : ℋ Pt) :
    L.g.Sym (Graft.cuspLow c) (uncurry d.T) (0, x) 1 1 once := by
  have t := Petal.carry (g.cusp_low hl x)
    (((g.ride (x 0) (P := Mask.limit 1)).jac_phi.fatten hl).lower le_top)
  simpa only [pullSym_apply] using! t

lemma H_uc (p : Point j x) : UCAt ⊤ (uncurry d.H) (0, x) := by
  obtain ⟨L, hl⟩ := larger K
  intro r hr
  evt [(g.source.bound _ p.here).uc r hr,
    (g.glue_neg x 0).uc r hr,
    (g.B_joint x).uc r hr, (g.T_high hl p).uc r hr] with a b c t
  exact ((a.add b).sub c).sub t

lemma T_add (t : ℋ ℝ) :
    Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), ∀ x : Pt, x 0 = z.2 →
      d.T z.1 x = (d.bend z.1).cusp j x +
        Pulse.signal j (d.bend z.1) ((if pin then 1 else z.1) • d.impulse) x) := by
  evt [g.bend_steady, g.bend_valid, g.fire.valid, g.ray t] with hp hb hf h
  filter_upwards [h] with z hz x hx
  have e : (d.lab z.1).g ((d.lab z.1).ray (x 0)) =
      ((d.bend z.1).play j).g ((d.lab z.1).ray (x 0)) := by
    rw [hx]; exact hz.value
  have v := Source.cusp_add (s := (d.lab z.1).slots (x 0))
    (g := ((d.bend z.1).play j).g ((d.lab z.1).ray (x 0)))
    (t := x 0) (x := X.tail x)
    (scale_good g.ground) g.ground.deck.good.pos
    ((hb 0).1.playlist.lower le_top) ((hf.smul (if pin then 1 else z.1)).playlist.lower le_top)
  unfold Plan.T Pulse.signal
  simp only [Chord.cusp, ← pullSym_apply, Play.cusp]
  have e' : ((d.bend z.1).play j).profile = (d.bend 0).profile := hp _
  rw [e, e']
  exact (congrArg (pullSym _) v).trans (map_add _ _ _)

/-! ### Primary remainder estimate -/

lemma H_pre (p : Point j x) (hc : Cv (j.ρ x) 0) (N : ℝ) :
    K.g.Sym ⊤ (uncurry d.H) (0, x) (k • fees j x)
      ((j.ρ x)^j.m * (k^(4 * c.W) * (j.ρ x)^Loop.bonus c + k^N)) once := by
  have hs := Point.strip_of hc
  have f := g.input.flash_bound g.ground g.venue g.order n g.settle.path x (p.band hs) hc N
  have h := g.settle.gap x p.here N
  have hr : K.g.Dom
      (j.ρ x ^ Tail.order c + k ^ N * j.ρ x ^ j.m)
      (j.ρ x ^ j.m * (k ^ (4 * c.W) * j.ρ x ^ Loop.bonus c + k^N)) := by
    dominance only [p.pos, p.small, gain g.ground]
  have ext := p.band hs |>.mono fun hb => cove_exterior g.ground g.venue
    ⟨band_cove g.ground hb.1, band_arena g.ground hb⟩
  refine (f.add ((h.mono hr).cost (fun i => ?_))).via_thick (g.H_uc p)
    (ext.mono fun e => thick_pair (g.venue.exterior_dense g.ground.deck e)) ?_
  · simp only [Pi.smul_apply, smul_eq_mul]
    dominance only
  · evt [g.T_add (x 0), g.source.exterior] with ht he
    filter_upwards [(at_time x).eventually ht] with z hz hex
    unfold Pulse.flash Scroll.gap uncurry Plan.H
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hz z.2 rfl, he _ hex.2]
    simp only [Scroll.evaluated, Plan.B_floor, Plan.bend, Plan.impulse, Plan.s, Pi.add_apply]
    abel

lemma H_deep (p : Point j x) (hd : K.Negl (j.ρ x)) (N : ℝ) :
    K.g.Sym ⊤ (uncurry d.H) (0, x) (fees j x)
      (k^N * j.ρ x ^ j.m) once := by
  refine Sym.absorb (fun a =>
    (g.H_pre p (Point.cv_deep hd) a).mono
      (by dominance only [p.pos, hd, margin (c := c)])) (fun i => ⟨1, ?_⟩) N
  simp only [Pi.smul_apply, smul_eq_mul]
  dominance only

lemma H_shallow (p : Point j x) (hc : Cv (j.ρ x) 0) (hd : ¬ K.Negl (j.ρ x)) :
    K.g.Sym ⊤ (uncurry d.H) (0, x) (k • fees j x)
      (k^(4*c.W) * j.ρ x ^ (j.m + Loop.bonus c)) once := by
  have : ¬ K.Negl (j.ρ x ^ Loop.bonus c) := by dominance only [p.pos, p.small, hd]
  obtain ⟨a, ha⟩ := not_forall.mp this
  exact (g.H_pre p hc a).mono (by dominance only [p.pos, ha])

/-! ### Below and in the upper quiet sector -/

lemma side : Ev (∀ y x, x ∈ j.arena → x ∈ cove j → freeSide j x →
    d.H y x = d.s.gap j (a k, y) x) := by
  evt [g.packed.neat, g.packed.focus, g.source.exterior, g.envelope,
    g.bend_valid] with hn hf he h hv
  intro y x hx hc hz
  have hex := cove_exterior g.ground g.venue ⟨hc, hx⟩
  have ho := free_tubes g.ground g.venue hc hz
  have off (θ) : d.s.V (a k, y) θ x = 0 := by
    ext l
    have hs : (Function.support (d.s.amp l).data).Finite := hn.finite l
    have h : ∀ i ∉ hs.toFinset, Rows.coef i (d.s.amp l) = 0 := by
      simp [Rows.coef]
    unfold Scroll.V
    rw [Sheet.eval_sum _ h]
    apply Finset.sum_eq_zero
    intro i _
    have hz : Rows.coef i (d.s.amp l) x = 0 :=
      congrFun (hf i x hex ho).eq_of_nhds l
    simp [hz]
  have low := (mute g.ground hz).self_of_nhds
  simp only [Plan.H, Plan.T, Scroll.gap, Pi.sub_apply, Pi.add_apply, he _ hex,
    (low _ (h.2 y)).2, (low (d.bend y) (hv y).2).2,
    Scroll.evaluated, off, smul_zero, add_zero, sub_zero, Plan.B_floor]
  abel

lemma H_below : Ev (∀ y, EqOn (d.H y) 0 (below j)) := by
  evt [g.side, g.settle.under, g.bend_valid] with h hu hv
  intro y x hx
  have ha := free_below g.ground hx
  have e := hu y (below_core g.ground hx)
  have t := ((mute g.ground ha).self_of_nhds (d.bend y) (hv y).2).2
  rw [h y x (below_arena g.ground hx) hx.1.1 ha]
  simp only [Scroll.gap, Pi.sub_apply, t, sub_zero]
  exact sub_eq_zero.mpr e

end Good

end

end Focus.Stem

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
