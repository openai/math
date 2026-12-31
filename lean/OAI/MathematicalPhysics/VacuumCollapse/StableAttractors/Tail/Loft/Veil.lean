module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.SecondRawSplice -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.FitsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.CuspAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.MessageBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.StageBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMotionBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Track -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.Bandstand

-- internal

/-!
# Cusp estimates in the wedge upgrade

This file gives sharp pointwise estimates for the messages on closed
punctured regions. We factor the cusp into the purely time-dependent
column (which will initially have limited regularity) and the full
spacetime message.

* Varying chart: `Play.displace` is the displacement to first order,
  `carry` is the action of the chart on linearized components.
* Cusp = post · page. Post is smooth in the hub (slots and metric
  value on axis); page (cut × message) doesn't see the dependent
  variables. `dcusp` is the derivative written in these terms.
  This expression facilitates changing extension, and replay of
  exact slot equations instead of affine slot curves.
* Geometry package `Loft.Good`; cusp estimates
  on `Closed` at depth `bad`. At effective pulse indices,
  `depth_bad` proves true pulse depth comparable to this.
* One-parameter test in `Cue.leaf_blend` using the cost
  calculus of `Track`. Gives sharp all-orders estimates of the
  message (`Good.page_sym`) and of its variation (even speed
  variation if we accept a loss).
* `Spool`: given graded-axis regularity, full (d)cusp symbol bounds.
  This will be the simple situation *after* a core representative
  with all orders has been obtained.
* Preliminary spatial estimates on the cusp and linearization
  (`seam`, `seam_lin`), allowing `LoftAPI` (lab regularity gain).
  Only low hub regularity needed here: the high **spatial** orders
  available even for the first jet are enough. Linear hypotheses
  for this (`Pilot`) allow speed, for use in `jets_linOrbit` later.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false

open Filter Topology

open scoped Dominance EvRW VDom

open Wedge Cyl ER Set Aug Gauge
open Source (Config)
open scoped Accelerate

-- Uniform assumptions (Ready; h in safe_y).

set_option linter.unusedSectionVars false

variable {c : Config} [c.Ready] {B : Loft c}

variable {I : ℋ (Set ℝ)} {y : ℋ (X 4)}

/-! ## The cusp decomposition and its variation -/

section
variable {p : Play c}

/-- Variation of components composed with chart. -/
def carry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Play c) (x : Run c ℝ) (f g : X 4 → E) (y : X 4) :=
  g (p.phi y) + fderiv ℝ f (p.phi y) (p.displace x y)

variable {y : X 4} {x : Run c ℝ}

lemma linG_eq (h : (p.pose (y 0)).Valid)
    (hf : DifferentiableAt ℝ p.g (p.phi y)) (hg : DifferentiableAt ℝ x.g (p.phi y)) :
    p.linG x y = carry p x p.g x.g y :=
  Play.linG_eq h hf hg

end

/-- Message multiplied by cut, independent of the evolving fields and slots. -/
def leaf (c : Config) (L : ℝ) (v : Feed ℝ) (y : X 4) (j : Source.Node c) : X 2 :=
  Source.cut (X.tail y) • Source.total c v.rates L (fun _ => v.profile) j.word y

def leafPlot (p : Play c) (u : Feed ℝ) (r : ℝ) := leaf c p.L (p.feed + r • u)

def var1 {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → E → F) (x : E) := deriv (fun r => f r x) 0

abbrev Hub (c : Config) := Ten ℝ × Source.Slots c
abbrev Leaf (c : Config) := Source.Node c → X 2

def Valid (z : Hub c) := Temporal (unpack z.1) ∧ z.2.Valid

def peg (z : Hub c) : Leaf c →L[ℝ] Ten ℝ :=
  Source.mixCLM c (Source.column z.1 z.2)

lemma peg_reg {z : Hub c} (hz : Valid z) : CAt ⊤ peg z :=
  Source.mix_reg hz.1 hz.2 contDiffAt_fst contDiffAt_snd

section
variable (p : Play c) (u : Feed ℝ) (x : Run c ℝ)

def hub (t : ℝ) : Hub c := (p.G (X.cons t focus), p.slots t)

/-- Hub variation: carried metric change on axis, and slot change. -/
def cog (t : ℝ) : Hub c :=
  (carry p x p.g x.g (X.cons t focus), x.slots t)

def post (t : ℝ) := peg (hub p t)
def dpost (t : ℝ) := fderiv ℝ peg (hub p t) (cog p x t)
def page := leaf c p.L p.feed
def dpage := var1 (leafPlot p u)

/-- Cusp variation in alignment coordinates. Agrees with `linCusp` for regular data. -/
def dcusp (y : X 4) :=
  dpost p x (y 0) (page p y) + post p (y 0) (dpage p u y)

lemma factor (y : X 4) :
    p.cusp y = post p (y 0) (page p y) := by
  rw [Play.cusp, Source.cusp, Source.singular_mix, ← map_smul]
  rfl

lemma page_eq (y : X 4) : leafPlot p u 0 y = page p y := by
  simp [leafPlot, page]

-- begin internal

/-- Differentiate any replay of the hub tangent. -/
private lemma cusp_jet {q : ℝ → Play c} {y : X 4}
    (hv : Valid (hub p (y 0)))
    (hq : Source.Run 0 (fun r => hub (q r) (y 0)) (hub p (y 0)) (cog p x (y 0)))
    (hj : Source.Run 0 (fun r => page (q r) y) (page p y) (dpage p u y)) :
    Source.Run 0 (fun r => (q r).cusp y) (p.cusp y) (dcusp p u x y) := by
  simp_rw [factor]
  exact (hq.map ((peg_reg hv).diff le_top)).clmApply hj

-- end internal

lemma lin_factor {y : X 4} (hv : Valid (hub p (y 0)))
    (hf : DifferentiableAt ℝ p.g (p.ray (y 0)))
    (hg : DifferentiableAt ℝ x.g (p.ray (y 0)))
    (hj : HasDerivAt (fun r => leafPlot p u r y) (dpage p u y) 0) :
    p.linCusp u x y = dcusp p u x y := /-impl-/ by
  let q (r : ℝ) := p.withVars (p.feed + r • u) (p.path + r • x)
  have h : q 0 = p := by simp [q, Play.withVars]
  refine (cusp_jet p u x (q := q) hv ?_ ⟨page_eq p u y, hj⟩).der.deriv
  exact ⟨by rw [h], (Play.dG_affine (z := X.cons (y 0) focus) u hv.2 hf hg).prodMk
    (hasDerivAt_affine ..)⟩

end

/-- Base price vector in the wedge. -/
def pulse (B : Loft c) (y : ℋ (X 4)) : ℋ (X 4) :=
  Source.pulseCost B.b (B.bad y) 1

-- begin internal

/-! ## Geometry of an active audience -/

namespace Good
open scoped Price
variable (h : B.Good)
include h

lemma feed : Ev (B.p.feed.Good c) := h.solves.mono fun g => g.2.2.1

lemma calibrated : Source.Calibrated B.G c B.b := h.src.calibrated

lemma m_range : Source.m B.b ∈ Icc (c.r - 1 : ℝ) (c.r + 1 : ℝ) := by
  have hv : |B.b.s - (c.r + 1 / 2 : ℝ)| < 1 / 10 := h.station.geometry.rates
  price only [hv, h.src.m_bounds]

lemma axis_tube (t : ℋ ℝ) : Ev (X.cons t focus ∈ tube 1) := by
  evt [h.axis t, h.wedge] with ht e
  rw [e] at ht; exact ht.1.1

lemma ray_lab {t : ℋ ℝ} (ht : Ev (t ∈ I)) : Ev (B.p.ray t ∈ B.p.lab I) :=
  ((h.axis t).and ht).mono fun hy => ⟨_, ⟨hy.1, hy.2⟩, rfl⟩

variable (hy : B.Closed I y)
include hy

lemma ne : Ev (X.tail y ≠ focus) := by
  unfold Closed at hy
  evt [hy, h.sound] with g hs
  rw [← hs.center]
  exact g.2.2

lemma safe_y : B.G.Safe (ball 1) (X.tail y) :=
  Safe.of_compact (ball_compact 1) (Ev.mono hy fun g => g.2.1.1.1)

lemma bad_pos : Ev (0 < B.bad y) := (h.bad_mem hy).mono fun g => g.1

lemma bad_le : Ev (B.bad y ≤ 1) := (h.bad_mem hy).mono fun g => g.2

lemma bad_bd : B.G.Dom (B.bad y) 1 := by vdom [h.bad_pos hy, h.bad_le hy]

lemma thickness {d : ℋ ℝ} (hd : ¬ B.G.Dom (1 : ℋ ℝ) d)
    (hr : B.G.Dom (B.D.ρ y) d) (hv : B.G.Dom (B.D.v y) d)
    (hl : Ev (B.D.lo (B.D.θ y) ≤ B.D.v y)) :
    Ev (y ∈ B.D.strip) := by
  have e : Ev (B.D.ρ y ≤ B.D.tail ∧ |B.D.v y| ≤ B.D.tail) := by
    have pos := h.sound.mono fun hs => hs.tail_pos
    apply Ev.and <;> dominance only [pos, h.tidy.tail, hr, hv, hd]
  unfold Closed at hy
  evt [hy, h.sound, e, hl] with g hs a b
  have cove : y ∈ B.D.cove (20 * B.D.tail) := by
    constructor <;> price only [a, hs.tail_pos, hs.lower, hs.upper]
  exact ⟨a.1, b, (hs.wedge_on_cove cove).mp g.2.1⟩

/-- On the strip this is the general depth–ρ comparison. Off the strip,
if depth were small we would find ourselves in the cove and above the
lower barrier — hence actually on the strip. -/
lemma depth_bad {A : ℋ (Set (X 3))} {n : ℋ ℤ}
    (hs : Source.StageScale B.G c B.b B.p.L A)
    (hl : Ev (∀ z ∈ A, B.D.lower * rho B.D.b (X.tail z) ≤ z 0))
    (hn : Ev (n ∈ Source.audience A B.b B.p.L (y 0) (X.tail y))) :
    let d : ℋ ℝ := depth B.b (n * B.p.L) (y 0)
    B.G.Dom (B.bad y) d ∧ B.G.Dom d (B.bad y) := by
  intro d
  obtain ⟨h₁, h₂⟩ := hs.depth_rho (d := d) hn (Ev.all rfl)
  have er : Ev (B.D.ρ y = rho B.b (X.tail (X.tail y - focus))) := by
    evt [h.sound, h.base] with g e; rw [Drum.ρ, e, Drum.θ, Drum.rel, g.center]
  evrw [← er] at h₁
  evrw [← er] at h₂
  by_cases a : Ev (y ∈ B.D.strip)
  · have e : Ev (B.bad y = B.D.ρ y) := a.mono fun g => depthBand g
    evrw [e]
    exact ⟨h₂, h₁⟩
  have e : Ev (B.bad y = 1) := (Ev.not_iff.mpr a).mono fun g => depthOff g
  evrw [e]
  refine ⟨?_, hs.level.depth_dom hn (Ev.all rfl) (h.safe_y hy).dom⟩
  by_contra hd
  apply a
  apply h.thickness hy hd h₂
  · have hv := hs.level.displacement (d := d) hn (Ev.all rfl) 0
    unfold Drum.v Drum.rel
    evrw [h.sound.mono fun s => s.center]
    simpa using hv
  evt [hy, hl, h.sound, hn, h.base] with c l g hn e
  rw [← e] at hn
  have side := locate_side g.center g.weights y (y 0 - n * B.p.L) B.D.lower
  exact le_of_not_gt fun d => (lt_lower g.weights c.2.2 d.le).not_ge (side.1.mp (l _ hn))

end Good

lemma tail_motion {G : Gauge} {q : ℕ∞} : G.Drift q X.tail y 1 1 :=
  Drift.pi fun i => Drift.coord_self i.succ (by change G.Dom _ (1 * 1); vdom [])

namespace Good
variable (h : B.Good) (hy : B.Closed I y)
include h hy

lemma pulse_lo (i : Fin 4) : B.G.Dom (1 : ℋ ℝ) (B.pulse y i) :=
  Source.Radio.pulseCost_lower h.calibrated (h.bad_pos hy) (h.bad_bd hy) i _

lemma pulse_hi (i : Fin 4) : B.G.Dom (B.pulse y i) (1 / B.bad y) := by
  induction i using Fin.cases with
  | zero =>
    change B.G.Dom (1 : ℋ ℝ) _
    dominance only [h.bad_pos hy, h.bad_bd hy]
  | succ j =>
    change B.G.Dom (1 * B.bad y ^ (-wt B.b j)) _
    dominance only [h.bad_pos hy, h.bad_bd hy, (h.src.wt_range j).2]

lemma cut : B.G.Sym ⊤ (fun y => Source.cut (X.tail y)) y (B.pulse y) 1 := by
  have ht : B.G.Drift ⊤ X.tail y (B.pulse y) 1 :=
    tail_motion.cost (h.pulse_lo hy)
  exact ht.smooth (fun y _ => Source.cut_reg y) (h.safe_y hy)

end Good

/-! ## Message tests -/

variable {u : ℋ (Feed ℝ)} {w : ℋ ℝ}

section
variable (B : Loft c) (u : ℋ (Feed ℝ))

/-- Admissible program test at price w, including speeds in one application. -/
structure Cue (w : ℋ ℝ) : Prop extends B.Good where
  variation (z : ℋ (X 3)) : B.G.Sym ⊤ u.profile z 1 w
  held : Contained B.G u.profile
  fitted : Ev (FitsLow B.D u.profile)
  valid : Ev (Source.Valid u.profile)
  speed : B.G.Dom u.speed w

def span : ℋ (Set (X 3)) := tsupport B.p.profile ∪ tsupport u.profile

def plot : ℋ (ℝ → Source.Profile) :=
  fun r => B.p.profile + r • u.profile

end

omit [c.Ready] in
lemma Good.cue_zero (h : B.Good) : B.Cue 0 1 where
  toGood := h
  variation _ := Sym.zero
  speed := Dom.zero
  valid := Ev.all Source.Valid.zero
  fitted := Ev.all (by intro; change FitsLow _ (0 : Source.Profile); simp [FitsLow])
  held := by change Contained _ (0 : ℋ Source.Profile); constructor <;> simp

namespace Cue
variable (h : B.Cue u w)
include h

lemma stage : Source.StageScale B.G c B.b B.p.L (B.span u) where
  toCalibrated := h.calibrated
  pos := by evrw [h.period]; exact Ev.all h.station.pos
  step := by evrw [h.period]; vdom [h.station.pos]
  tight := by
    evt [h.feed, h.valid] with g v
    exact g.profile.tight.union v.tight
  limited_box z hz := (Ev.or_iff.mp hz).elim (h.contained.bounded z) (h.held.bounded z)
  off z hz := (Ev.or_iff.mp hz).elim (h.contained.off z) (h.held.off z)

lemma fits_span : Ev (∀ z ∈ B.span u, B.D.lower * rho B.D.b (X.tail z) ≤ z 0) := by
  evt [h.fits, h.fitted] with a b
  exact fun z hz => Or.elim hz (a z) (b z)

omit h in
lemma subset [Cur] (r : ℝ) : tsupport (B.plot u r) ⊆ B.span u :=
  (tsupport_add B.p.profile (r • u.profile)).trans (union_subset_union Subset.rfl
    (tsupport_smul_subset_right (fun _ => r) _))

variable (hy : B.Closed I y)
include hy

lemma depth_test (n : ℋ ℤ)
    (hn : Ev (n ∈ Source.audience (B.span u) B.b B.p.L (y 0) (X.tail y))) :
    Ev (0 < B.bad y) ∧
      B.G.Dom (B.bad y) (depth B.b (n * B.p.L) (y 0)) ∧
      B.G.Dom (depth B.b (n * B.p.L) (y 0)) (B.bad y) :=
  ⟨h.bad_pos hy, h.depth_bad hy h.stage h.fits_span hn⟩

lemma time_pay {n : ℋ ℤ}
    (hn : Ev (n ∈ Source.audience (B.span u) B.b B.p.L (y 0) (X.tail y))) :
    B.G.Dom (B.bad y) (1 + |y 0 - n * B.p.L|)⁻¹ := by
  obtain ⟨_, a, b⟩ := h.depth_test hy n hn
  let d : ℋ ℝ := depth B.b (n * B.p.L) (y 0)
  have pos : Ev (0 < d) := Ev.all (Real.exp_pos _)
  have ht := Source.Radio.time_loss h.calibrated (d := d) (Ev.all rfl)
    (b.trans (h.bad_bd hy)) 1 zero_lt_one
  change B.G.Dom _ d at a
  dominance only [a, ht, pos]

end Cue

/-! ### Plot test

On a plot through the two profiles, the parameter shift is charged at price w.
As in `Track`, two or more parameter shifts are not priced; even when w
vanishes we can do the whole calculation directly. With a speed variation
we raise this price to w/bad to absorb the time loss (only logarithmic
in depth). -/

private lemma blend_line {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Gauge} {y : ℋ E} {f g : ℋ (E → F)} {s : ℋ ℝ} {cap : ℋ (ι → ℝ)}
    (hf : G.Sym ⊤ f y cap s) (hg : G.Sym ⊤ g y cap (s * w)) :
    Blend G (fun p => f + p 0 • g) y w cap s :=
  (line_test hf.uc hg.uc).blend hf hg

private lemma Cue.plot_blend (h : B.Cue u w) (z : ℋ (X 3)) :
    Blend B.G (fun p => B.plot u (p 0)) z w 1 1 :=
  blend_line (h.profile z) (by simpa using h.variation z)

private lemma Cue.leaf_blend (h : B.Cue u w) (hy : B.Closed I y)
    (hs : B.G.Dom u.speed (w * B.bad y)) :
    Blend B.G (fun p => leafPlot B.p u (p 0)) y w (B.pulse y) (B.bad y ^ Source.m B.b) := by
  let v : ℋ (Pin → Rates) := fun p => B.b + p 0 • u.speed
  have e : Ev (v 0 = B.b) := Ev.all (by simp [v])
  -- Use `Blend` for the affine rate path too (dummy spatial argument).
  have hv : B.G.Drift ⊤ v 0 (fun _ => w) (B.bad y) Mask.simple := by
    have t : Blend B.G (fun p (_ : ℝ) => p 0 • u.speed) 0 w 1 (B.bad y) := by
      have hg : B.G.Sym ⊤ (fun _ : ℝ => u.speed) 0 1 (B.bad y * w) :=
        Sym.const (by vdom [hs])
      simpa only [zero_add] using! blend_line (f := 0) .zero hg
    exact (Drift.const B.b).add t.onBase.drift

  -- Each component is now covered by the sharp message estimate.
  refine Sym.pi fun j => ?_
  change Blend _ (fun p y => Source.cut (X.tail y) • Source.total c
    (B.p.rates + p 0 • u.speed) B.p.L (fun _ => B.plot u (p 0)) j.word y) _ _ _ _
  evrw [h.rates]
  have r := Source.sym_total (v := v) (c := c) (w := j.word) (k := ⊤) (x := y)
    (φ := fun p _ => B.plot u (p 0)) (B := B.span u) (L := B.p.L)
    (d := B.bad y) (R := 1) (s := 1) (cap := fun _ => w) (M := Mask.simple)
    (by evrw [e]; exact h.stage.level) (h.ne hy)
    (by evrw [e]; exact h.depth_test hy)
    (Ev.all (Eventually.of_forall fun p _ => subset _)) .refl
    (fun _ _ => (h.plot_blend _).lower le_top)
    hv.uc.continuous (by
      intro n hn
      apply hv.mono
      evrw [e] at hn
      simpa only [one_mul] using h.time_pay hy hn)
  evrw [e] at r
  have d : Blend B.G (fun _ y => Source.cut (X.tail y)) y w (B.pulse y) 1 :=
    (static_test (h.cut hy).uc).blend (h.cut hy) .zero
  exact (d.smul r).mono (by
    simp only [one_pow, one_mul]
    dominance only [h.bad_pos hy, h.bad_bd hy, j.gain_nonneg h.src])

-- end internal

/-- The signature depth estimate for the cut message list. -/
lemma Good.page_sym (h : B.Good) (hy : B.Closed I y) :
    B.G.Sym ⊤ (page B.p) y (B.pulse y) (B.bad y ^ Source.m B.b) := /-impl-/
  (h.cue_zero.leaf_blend hy .zero).onFiber.congr
    (Ev.all (Eventually.of_forall fun _ => (page_eq ..).symm))

-- begin internal

lemma Cue.mono {v : ℋ ℝ} (h : B.Cue u w) (d : B.G.Dom w v) : B.Cue u v :=
  { h with variation := fun z => (h.variation z).mono d, speed := h.speed.trans d }

private lemma Cue.general (h : B.Cue u w) (hy : B.Closed I y) :
    Blend B.G (fun p => leafPlot B.p u (p 0)) y (w / B.bad y) (B.pulse y)
      (B.bad y ^ Source.m B.b) :=
  (h.mono (by dominance only [h.bad_pos hy, h.bad_bd hy])).leaf_blend hy
    (by dominance only [h.speed, h.bad_pos hy])

private lemma Cue.test (h : B.Cue u w) (hy : B.Closed I y) :
    Track (fun p => leafPlot B.p u (p 0)) y (page B.p) (dpage B.p u) := by
  obtain ⟨_, g⟩ := Plot.tracks (h.general hy).uc
  refine g.follows (Ev.all (Eventually.of_forall fun _ => page_eq ..)) ?_
  exact g.jet.mono fun e => e.mono fun _ d => d.der.deriv.symm

lemma Cue.dpage_sym (h : B.Cue u w) (hy : B.Closed I y) :
    B.G.Sym ⊤ (dpage B.p u) y (B.pulse y) (B.bad y ^ (Source.m B.b - 1) * w) :=
  ((h.test hy).sway (h.general hy)).mono (by dominance only [h.bad_pos hy])

lemma Cue.tight_dpage (h : B.Cue u w) (hy : B.Closed I y) (hs : Ev (u.speed = 0)) :
    B.G.Sym ⊤ (dpage B.p u) y (B.pulse y) (B.bad y ^ Source.m B.b * w) :=
  (h.test hy).sway (h.leaf_blend hy (by evrw [hs]; exact .zero))

lemma Cue.dpage_has (h : B.Cue u w) (hy : B.Closed I y) :
    Ev (∀ᶠ z in 𝓝 y, HasDerivAt (fun r => leafPlot B.p u r z) (dpage B.p u z) 0) :=
  (h.test hy).jet.mono fun e => e.mono fun _ d => d.der

/-! ## Acting by the chart -/

variable {q : ℕ∞} {x : ℋ (Run c ℝ)} {L : ℋ ℝ} {t : ℋ ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Gauge}

lemma axis_sym {f : ℋ (X 4 → E)}
    (hf : G.Sym q f (X.cons t focus) (fun _ => L) w) :
    G.Sym q (fun t => f (X.cons t focus)) t (fun _ => L) w := by
  have s : G.Fits q (fun t => X.cons t focus) t (fun _ => L) (fun _ => L) :=
    Fits.xcons .id (.const _)
  exact s.postSym hf

lemma inflate_fits {F ι κ : Type} [Axes E ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Axes F κ] {f : ℋ (E → F)} {z : ℋ E} (hf : G.Drift q f z 1 1)
    (hL : G.Dom (1 : ℋ ℝ) L) :
    G.Fits q f z (fun _ => L) (fun _ => L) :=
  (hf.raise_unit hL).fits fun _ => by dominance only [hL]

lemma now : G.Drift q (fun y : X 4 => y 0) y 1 1 :=
  Drift.coord_self 0 (by change G.Dom _ (1 * 1); vdom [])

/-- The hub's regularity (as a function of time) is all we need for
transporting by the chart and cusp estimates. -/
structure Spool (B : Loft c) (q : ℕ∞) : Prop extends B.Good where
  axle (t : ℋ ℝ) : B.G.Sym q (hub B.p) t 1 1

lemma Good.safe_hub (h : B.Good) (t : ℋ ℝ) :
    B.G.Safe {z | Valid z} (hub B.p t) :=
  ((h.temporal (h.ray t)).prod (h.safe_slots t)).liftFromOrdinary

lemma Good.chart_control (h : B.Good) (hs : B.G.Sym q B.p.slots (y 0) 1 1) :
    B.G.Drift q B.p.phi y 1 1 ∧ B.G.Drift q B.p.psi y 1 1 :=
  Source.chart_drift hs.fst.fst (h.pose _).liftFromOrdinary

lemma Good.spool_via (h : B.Good) {g : ℋ TenF}
    (hs : ∀ t : ℋ ℝ, B.G.Sym q B.p.slots t 1 1)
    (hg : ∀ t : ℋ ℝ, B.G.Sym q g (B.p.ray t) 1 1)
    (he : ∀ t : ℋ ℝ, Ev (g (B.p.ray t) = B.p.g (B.p.ray t))) : B.Spool q := by
  refine ⟨h, fun t => Sym.prodMk ?_ (hs t)⟩
  have r := (h.chart_control (y := X.cons t focus) (hs t)).1
  refine (axis_sym (L := 1) (r.fits_one.postSym (hg t))).congr ?_
  have e : Ev (∀ t, g (B.p.ray t) = B.p.g (B.p.ray t)) := Ev.forall_iff.mpr he
  exact e.mono fun g => Eventually.of_forall fun t => (g t).symm

lemma Good.spool (h : B.Good) : B.Spool c.W :=
  h.spool_via (fun t => (h.slots_low t).of_ordinary)
    (fun t => (h.g_low (h.ray t)).of_ordinary) (fun _ => Ev.all rfl)

namespace Spool
variable (h : B.Spool q)
include h

lemma lower {q' : ℕ∞} (hq : q' ≤ q) : B.Spool q' :=
  ⟨h.toGood, fun t => (h.axle t).lower hq⟩

lemma phi : B.G.Drift q B.p.phi y 1 1 := (h.chart_control (h.axle _).snd).1
lemma psi : B.G.Drift q B.p.psi y 1 1 := (h.chart_control (h.axle _).snd).2

lemma displace_sym (hL : B.G.Dom (1 : ℋ ℝ) L)
    (hx : B.G.Sym q x.slots (y 0) (fun _ => L) w) :
    B.G.Sym q (B.p.displace x) y (fun _ => L) w :=
  Play.displace_cost hL (h.axle _).snd.fst.fst (h.pose _).liftFromOrdinary hx

variable (hL : B.G.Dom (1 : ℋ ℝ) L) {f g : ℋ (X 4 → E)}
include hL

lemma align (hf : B.G.Sym q f (B.p.phi y) (fun _ => L) w) :
    B.G.Sym q (f ∘ B.p.phi) y (fun _ => L) w :=
  (inflate_fits (h.phi (y := y)) hL).postSym hf

lemma unalign (hf : B.G.Sym q f (B.p.psi y) (fun _ => L) w) :
    B.G.Sym q (f ∘ B.p.psi) y (fun _ => L) w :=
  (inflate_fits (h.psi (y := y)) hL).postSym hf

lemma carry_sym
    (hf : ∀ i, B.G.Sym q (pd i f) (B.p.phi y) (fun _ => L) 1)
    (hg : B.G.Sym q g (B.p.phi y) (fun _ => L) w)
    (hx : B.G.Sym q x.slots (y 0) (fun _ => L) w) :
    B.G.Sym q (carry B.p x f g) y (fun _ => L) w := by
  unfold carry
  apply (h.align (y := y) hL hg).add
  simp_rw [fderiv_eq_sum]
  apply Sym.sum
  intro i _
  simpa only [mul_one] using! ((h.displace_sym (y := y) hL hx).coord i).smul
    (h.align (y := y) hL (hf i))

end Spool

lemma Spool.post_sym (h : B.Spool q) (t : ℋ ℝ) : B.G.Sym q (post B.p) t 1 1 :=
  (h.axle t).smooth (fun _ hz => (peg_reg hz).lower le_top) (h.safe_hub t)

lemma Spool.dpost_sym (h : B.Spool q) (hL : B.G.Dom (1 : ℋ ℝ) L)
    (hx : B.G.Sym q (cog B.p x) t (fun _ => L) w) :
    B.G.Sym q (dpost B.p x) t (fun _ => L) w :=
  (h.axle t).drift.iso_tangent (fun _ => peg_reg) (h.safe_hub t) hL hx

lemma Spool.cusp_sym (h : B.Spool q) (hy : B.Closed I y) :
    B.G.Sym q B.p.cusp y (B.pulse y) (B.bad y ^ Source.m B.b) := by
  have p : B.G.Sym q (fun y : X 4 => post B.p (y 0)) y (B.pulse y) 1 :=
    ((now.fits_one).postSym (h.post_sym _)).cost (h.pulse_lo hy)
  simp_rw [show ∀ p : Play c, p.cusp = _ from fun p => funext (factor p)]
  simpa only [one_mul] using p.eval ((h.page_sym hy).lower le_top)

lemma Spool.dcusp_sym (h : B.Spool q) (hy : B.Closed I y)
    (hL : B.G.Dom (1 : ℋ ℝ) L) (hc : B.Cue u w)
    (hs : Ev (u.speed = 0))
    (hx : B.G.Sym q (cog B.p x) (y 0) (fun _ => L) w) :
    B.G.Sym q (dcusp B.p u x) y (fun i => L * B.pulse y i) (w * B.bad y ^ Source.m B.b) := by
  apply Sym.add
  · have p := (inflate_fits now hL).postSym (h.dpost_sym hL hx)
    exact (p.cost fun i => by vdom [h.pulse_lo hy i]).eval
      (((h.page_sym hy).lower le_top).cost fun _ => by vdom [hL])
  · have p := (now (y := y)).fits_one.postSym (h.post_sym _)
    have e := (p.cost (h.pulse_lo hy)).eval ((hc.tight_dpage hy hs).lower le_top)
    exact (e.cost fun _ => by vdom [hL]).mono (by vdom [])

lemma Good.lower_silent (h : B.Good) (hy : B.Closed I y)
    (hl : Ev (B.D.v y ≤ B.D.lo (B.D.θ y))) :
    Ev (B.p.cusp =ᶠ[𝓝 y] 0) := by
  evt [h.sound, h.base, h.rates, h.fits, show Ev _ from hy, hl] with s b r f g l
  exact FitsLow.cusp_lo s.center s.weights f (b.trans r.symm) g.2.2 l

lemma Cue.lower_dcusp (h : B.Cue u w) (hy : B.Closed I y)
    (hl : Ev (B.D.v y ≤ B.D.lo (B.D.θ y))) (hs : Ev (u.speed = 0)) :
    Ev (dcusp B.p u x =ᶠ[𝓝 y] 0) := by
  evt [h.sound, h.base, h.rates, h.fits_span, show Ev _ from hy, hl, hs] with s b r f g l e
  filter_upwards [silent_lo s.center s.weights g.2.2 l] with z hz
  have t (a : ℝ) : leafPlot B.p u a z = 0 := by
    funext j
    change Source.cut _ • Source.message c (B.p.rates + a • u.speed) B.p.L
      (fun _ => B.plot u a) j.word _ _ = 0
    have hf := hz c (fun _ => B.plot u a) (fun _ k hk => f _ (subset a hk)) B.p.L
    rw [e, smul_zero, add_zero, r, ← b, hf.1, smul_zero]
  simp [dcusp, ← page_eq B.p u, dpage, var1, t]

/-! ## Preliminary seam

The page estimates pass both spatial tests for `Seam`: many derivatives
with no cost, all derivatives with inverse-depth cost (we test the first
spacetime jet also). Post depends only on time, so already a first-order
spool is plenty for `post_thin`. -/

open DataJet (First slice_sym)

/-- Change of two isotropic prices. -/
lemma recost {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Gauge} {f : ℋ (E → F)}
    {y : ℋ E} {w' L' : ℋ ℝ}
    (h : G.Sym q f y (fun _ => L) w)
    (hw : ∀ n : ℕ, n ≤ q → G.Dom (w * L ^ n) (w' * L' ^ n)) :
    G.Sym q f y (fun _ => L') w' :=
  ⟨h.uc, fun js jl jm => (h.bound js jl jm).trans (by simpa using hw js.length jl)⟩

lemma one_W : (1 : ℕ∞) ≤ c.W := le_trans (by decide) c.two_W

/-- Either test of spatial regularity. -/
inductive Test (B : Loft c) (y : ℋ (X 4)) : ℕ∞ → (ℋ ℝ) → Prop
  | low : Test B y (k c) 1
  | high : Test B y ⊤ (1 / B.bad y)

namespace Good
open scoped Source.Config
variable (h : B.Good) (hy : B.Closed I y) (test : Test B y q (@L))
include h hy test

lemma test_price {a : ℝ} (ha : (k c : ℝ) + 1 ≤ a) (n : ℕ) (hn : n ≤ q) :
    B.G.Dom ((B.bad y ^ a * w * (1 / B.bad y)) * (1 / B.bad y) ^ n) (w * L ^ n) := by
  cases test
  · have : n ≤ k c := by exact_mod_cast hn
    dominance only [ha, this, h.bad_pos hy, h.bad_bd hy]
  · dominance only [ha, h.bad_pos hy, h.bad_bd hy]

lemma page_thin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    {a : ℝ} (ha : Source.m B.b - 1 ≤ a)
    (hf : B.G.Sym ⊤ f y (B.pulse y) (B.bad y ^ a * w)) :
    First B.G q f y L w := by
  have hf' := hf.cost (h.pulse_hi hy)
  have hm : (k c : ℝ) + 1 ≤ a := by
    budget c [ha, h.m_range.1] [k]
  have hd : B.G.Dom (1 : ℋ ℝ) (1 / B.bad y) := by dominance only [h.bad_pos hy, h.bad_bd hy]
  refine ⟨?_, fun i => recost (slice_sym (hf'.pd i le_top)) (h.test_price hy test hm),
    hf.uc.ev_one le_top⟩
  exact recost (slice_sym ((hf'.mono (by vdom [hd])).lower le_top)) (h.test_price hy test hm)

lemma basic_thin : First B.G q (page B.p) y L 1 :=
  h.page_thin hy test (sub_le_self _ zero_le_one)
    (by simpa using h.page_sym hy)

omit hy test in
lemma post_thin :
    First B.G q (fun y => post B.p (y 0)) y L 1 :=
  .time ((h.spool.post_sym _).lower one_W)

lemma cusp_thin : First B.G q B.p.cusp y L 1 := by
  have e := h.post_thin.eval (h.basic_thin hy test)
  simp only [one_mul] at e
  exact e.congr (Ev.all (Eventually.of_forall (factor _)))

lemma dcusp_thin (hc : B.Cue u w)
    (hx : B.G.Sym 1 (cog B.p x) (y 0) 1 w) :
    First B.G q (dcusp B.p u x) y L w := by
  have d : First B.G q (fun y => dpost B.p x (y 0)) y L w :=
    .time ((h.spool.lower one_W).dpost_sym .refl hx)
  apply First.add
  · simpa using d.eval (h.basic_thin hy test)
  · simpa using h.post_thin.eval (h.page_thin hy test le_rfl (hc.dpage_sym hy))

end Good

lemma Good.valid_hub (h : B.Good) :
    Ev (∀ t, Valid (hub B.p t)) :=
  Ev.forall_iff.mpr fun t => (h.safe_hub t).mem

lemma Good.diff_ray (h : B.Good) :
    Ev (∀ t, DifferentiableAt ℝ B.p.g (B.p.ray t)) :=
  Ev.forall_iff.mpr fun t => (h.g_low (h.ray t)).uc.diff one_W

lemma Closed.time_in (hy : B.Closed I y) : Ev (y 0 ∈ I) :=
  Ev.mono hy fun g => g.1

lemma stitch {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} (h : B.Good)
    (hf : ∀ (y : ℋ (X 4)), B.Closed I y → ∀ {q} {L}, Test B y q L →
      First B.G q f y L (w (y 0))) :
    B.Seam I w f where
  low y hy := hf y (h.open_closed hy) .low
  high y hy := hf y (h.open_closed hy) .high

lemma Good.seam (h : B.Good) : B.Seam univ 1 B.p.cusp :=
  stitch h fun _ hy => h.cusp_thin hy

lemma Good.warm (h : B.Good) : B.Warm univ 1 1 B.p.g :=
  h.nonlinear h.seam

abbrev substitute (x : Run c ℝ) (q : TenF) : Run c ℝ := (q, x.slots)

/-- Low linear hypotheses (speed allowed). -/
structure Pilot (B : Loft c) (I : ℋ (Set ℝ)) (R : ℋ ℝ) (w : ℋ (ℝ → ℝ))
    (u : ℋ (Feed ℝ)) (x : ℋ (Run c ℝ)) : Prop extends B.Good where
  primed : B.Fresh
  prices : B.Prices I R w
  paid_in : B.Input I R w (u.force ∘ B.p.phi)
  line : B.Line I w u x
  cue (t : ℋ ℝ) (ht : Ev (t ∈ I)) : B.Cue u (w t)

namespace Pilot
variable {w : ℋ (ℝ → ℝ)} {R : ℋ ℝ} (h : B.Pilot I R w u x)
include h

lemma low_x (ht : Ev (t ∈ I)) :
    B.G.Sym c.W x.g (B.p.ray t) 1 (w t) := by
  have h0 := h.line.g _ (h.ray_lab ht)
  evrw [show Ev (B.p.ray t 0 = t) from Ev.all (B.p.phi_time _)] at h0
  exact h0

lemma low_cog (ht : Ev (t ∈ I)) :
    B.G.Sym 1 (cog B.p x) t 1 (w t) := by
  have lo : (1 : ℕ∞) ≤ c.W := one_W
  have hslot := (h.line.slots _ ht).lower lo
  have hg := h.g_low (h.ray t)
  have hc := (h.spool.lower lo).carry_sym (y := X.cons t focus) (L := 1) .refl (f := B.p.g)
    (fun i => by
      simpa using! (hg.pd i c.two_W).of_ordinary)
    ((h.low_x ht).lower lo) hslot
  exact (axis_sym (L := 1) hc).prodMk hslot

lemma dx_ray : Ev (∀ t ∈ I, DifferentiableAt ℝ x.g (B.p.ray t)) :=
  Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
    (h.low_x ht).uc.diff one_W

lemma dcusp_substitute {q : ℋ TenF}
    (hg : Ev (∀ t ∈ I, DifferentiableAt ℝ q (B.p.ray t)))
    (he : Ev (EqOn q x.g B.p.domain))
    (hy : B.Closed I y) :
    Ev (B.p.linCusp u (substitute x q) =ᶠ[𝓝 y] dcusp B.p u x) := by
  have r : Ev (∀ t, B.p.ray t ∈ B.p.domain) := Ev.forall_iff.mpr h.ray
  evt [h.valid_hub, h.diff_ray, hg, h.prices.past, hy.time_in, he, r,
    (h.cue _ hy.time_in).dpage_has hy] with v f g a b he r e
  filter_upwards [(continuous_apply 0).continuousAt.eventually (a.open_set.mem_nhds b), e]
    with z hz hj
  rw [lin_factor _ _ _ (v _) (f _) (g _ hz) hj]
  have d : cog B.p (substitute x q) (z 0) = cog B.p x (z 0) :=
    Prod.ext (congrArg (· + _) (he (r _))) rfl
  unfold dcusp dpost
  rw [d]

lemma dcusp_formula (hy : B.Closed I y) :
    Ev (B.p.linCusp u x =ᶠ[𝓝 y] dcusp B.p u x) :=
  h.dcusp_substitute h.dx_ray (Ev.all fun _ => rfl) hy

lemma seam_lin : B.Seam I w (B.p.linCusp u x) := by
  apply stitch h.toGood
  intro y hy q L tc
  exact (h.dcusp_thin hy tc (h.cue _ hy.time_in) (h.low_cog hy.time_in)).congr
    (h.dcusp_formula hy)

lemma relief : B.Warm I R w x.g :=
  h.linear h.primed h.prices h.line h.paid_in h.seam_lin

end Pilot

-- end internal

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
