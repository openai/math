module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondTailWinding
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Foundation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPullSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailArena
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Rig geometry

[V] H5/K2, for TransportBase.

* Geometry at a deep point: pull, conormal, time speed, comoving
  phase and frame change, including comparisons to limiting data.
* Bounds on the optical phase in comoving coordinates for the
  commutator test of ClockLab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate FastAdditive
open ER Wedge Cyl
open Source (Config)

variable {c : Config}

open Focus Veil

open Focus.Job.Venue

abbrev Endom := Wind.MatrixE

/-! ### Setting up the clock site -/

/-- Fixing the beam in the context of a venue on a station. -/
structure Site (c : Config) where
  j : Job c
  v : j.Venue
  sound : v.Sound
  deck : j.root.Deck j.D
  i : j.Id

namespace Site
open StableAttractors.Extensions
open scoped ER.PolyRel.Tactic
variable (a : Site c)

-- Shorthand for the various objects furnished at a site.

abbrev s := a.j.root
abbrev D := a.j.D
abbrev B := a.j.base
abbrev b := a.j.beam a.i
abbrev g := a.B.pull
abbrev G := a.j.G
abbrev σ := a.v.sail a.i
abbrev φ := a.b.phase
abbrev χ := a.v.fly a.i
abbrev W := 32*a.j.w
abbrev w := 24*a.j.w

/-- Early rig region. Here z runs in the rig, a.χ z in aligned coordinates;
a.g is the base metric in aligned coordinates, a.φ the beam phase. -/
def rig := a.v.rig univ a.i 0 a.w

abbrev speed : Pt → ℝ := sweep a.j a.i ∘ a.χ
/-- Exact homogeneous transport generator in rig time (`Wind.Point.front`). -/
abbrev M : Pt → Endom := Wind.gen a.v a.i

lemma play : Skein.Play a.v := ⟨a.sound, a.deck⟩
lemma gap : a.w < a.W := Wind.widen a.play

abbrev At := Wind.Point a.v a.i

section
variable {a} {z : Pt}

lemma region (hz : z ∈ a.rig) : ∀ᶠ y in 𝓝 z, a.At y := Wind.region a.play le_rfl hz

lemma point (hz : z ∈ a.rig) : a.At z := Wind.point a.play le_rfl hz

namespace At
variable (h : a.At z)
include h

lemma arena : a.χ z ∈ a.j.arena := h.onRay.arena

lemma phase : CAt ⊤ a.φ (a.χ z) := (a.sound.beam a.i).phase_reg h.punct

lemma null : Raw.bil (invTen (a.g (a.χ z))) (grad4 a.φ (a.χ z)) (grad4 a.φ (a.χ z)) = 0 := by
  rw [Raw.bil, invTen_unpack]
  exact ((a.sound.beam a.i).eikonal h.punct).self_of_nhds.2.1

variable [c.Ready]

lemma metric : CAt ⊤ a.g (a.χ z) := a.deck.pull_smooth _ h.arena
lemma temporal : Temporal (a.G (a.χ z)) := a.deck.temporal h.arena.1

lemma speed_reg : CAt ⊤ a.speed z := by
  have hi := ((invTen_cAt h.det).chain h.metric).chain h.flyCat
  have hp := (grad4_cAt (k := ⊤) h.phase).chain h.flyCat
  unfold speed sweep
  rw [Function.comp_def]
  polysmooth

end At
end

/-! ### The deep end -/

open Focus.Job
abbrev d (z : Pt) := depth a.D.b 0 (z 0)
abbrev ε (z : Pt) := (a.d z) ^ bonus c

section
open scoped Price
variable [c.Ready]

lemma good : Source.Good c a.D.b := by
  rw [a.deck.nest.rates]
  exact a.deck.good.source

lemma sail_bonus : bonus c ≤ 0.2 * αs a.D.b 0 := by
  change 0.15 * c.α ≤ 0.2 * a.D.b.α 0
  price only [(a.good.α_bounds 0).1, c.α_pos]

lemma wt_bonus (i : Fin 3) : bonus c ≤ wt a.D.b i := by
  induction i using Fin.cases with
  | zero =>
    change 0.15 * c.α ≤ 1
    price only [a.good.α_small]
  | succ i =>
    change 0.15 * c.α ≤ a.D.b.α i
    price only [(a.good.α_bounds i).1, c.α_pos]
end

/-- A deep end point on the rig comes with standard parts ζ
(spatial label), τ (time reduced by the period). -/
structure Deep (z : ℋ Pt) where
  rigmem : Ev (z ∈ a.rig)
  early : Follows (z 0) atBot
  ζ : X 3
  spatial : Cv (X.tail z) ζ
  patch : ζ ∈ a.v.patch a.i a.W
  τ : ℝ
  n : ℋ ℤ
  shift : Cv (z 0 + n * a.s.L) τ

lemma reduce (t : ℋ ℝ) : ∃ (n : ℋ ℤ) (τ : ℝ), Cv (t + n * a.s.L) τ :=
  slip_time_cv a.deck.good.pos t

variable {a} {z : ℋ Pt}

lemma dichotomy (hz : Ev (z ∈ a.rig)) :
    (∃ y ∈ a.rig, Cv z y) ∨ Nonempty (a.Deep z) := by
  obtain ⟨ζ, hζ, hs⟩ := exists_cv_mem (a.sound.patch_compact a.i a.gap.le)
    (x := X.tail z) (hz.mono fun h => h.2.1)
  by_cases he : ∀ x : ℝ, Ev (z 0 ≤ x)
  · obtain ⟨n, τ, hn⟩ := a.reduce (z 0)
    exact .inr ⟨⟨hz, tendsto_atBot.mpr he, ζ, hs, a.v.patch_mono a.i a.gap.le hζ, τ, n, hn⟩⟩
  obtain ⟨x, hx⟩ := not_forall.mp he
  obtain ⟨t, ht, ht'⟩ := exists_cv_mem (s := Icc x (a.v.cut a.i)) isCompact_Icc (x := z 0)
    (((Ev.not_iff.mpr hx).and hz).mono fun h => ⟨le_of_not_ge h.1, h.2.1⟩)
  exact .inl ⟨X.cons t ζ, ⟨ht.2, by rwa [X.tail_cons], trivial⟩,
    Cv.congr_ev (ht'.xcons hs) (Ev.all (X.cons_tail z))⟩

/-! Some jet combinators for error estimates (unit costs). -/

section
variable {E F H ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [Axes E ι] {x : ℋ E} {f : ℋ (E → F)} {r : ℋ (E → ℝ)} {u : ℋ ℝ}

abbrev Jets (x : ℋ E) (u : ℋ ℝ) (f : ℋ (E → F)) := ordinary.Sym ⊤ f x 1 u

lemma diff (i : ι) (hf : Jets x u f) : Jets x u (pd i f) := by
  simpa only [Pi.one_apply, mul_one] using hf.pd i (l := ⊤) le_top

lemma cst (v : F) : Jets x 1 (fun _ => v) :=
  Gauge.Sym.const cv_const.dom

lemma times (hr : Jets x 1 r) (hf : Jets x u f) :
    Jets x u (fun y => r y • f y) := by simpa only [one_mul] using hr.smul hf

lemma times' (hr : Jets x u r) (hf : Jets x 1 f) :
    Jets x u (fun y => r y • f y) := by simpa only [mul_one] using hr.smul hf

variable {L : ℋ (E → F →L[ℝ] H)}

lemma act (hl : Jets x 1 L) (hf : Jets x u f) : Jets x u (fun y => L y (f y)) := by
  simpa only [one_mul] using hl.eval hf

lemma act' (hl : Jets x u L) (hf : Jets x 1 f) : Jets x u (fun y => L y (f y)) := by
  simpa only [mul_one] using hl.eval hf

omit [NormedSpace ℝ F] in
lemma perturb {v v' : ℋ F} {v₀ : F} (hv : Cv v' v₀) (he : Cv (v - v') 0) :
    Cv v v₀ := by simpa only [zero_add, sub_add_cancel] using he.add hv

end

def head (x : Pt) := x 0

lemma head_fit : ordinary.Fits ⊤ head z 1 1 :=
  (Gauge.Drift.id.apply 0).fits_one

lemma spatial_drift : ordinary.Drift ⊤ (fun y => X.tail y) z 1 1 :=
  Gauge.Drift.id.clm (X.tailL 3)

lemma d_pow (a' : Site c) (z' : ℋ Pt) (r : ℝ) :
    Jets z' (a'.d z' ^ r) (fun y => a'.d y ^ r) :=
  (sym_depth ..).comp head_fit

section
variable (a)

abbrev comov := com a.D.o a.D.b 0
abbrev back := uncom a.D.o a.D.b 0

/-- Position of the rig point in comoving coordinates. -/
def Y := a.back ∘ a.χ

lemma Y_time (x : Pt) : a.Y x 0 = x 0 := rfl
lemma comov_Y (x : Pt) : a.comov (a.Y x) = a.χ x := com_uncom ..

/-- The aligned axis point. -/
def center (t : ℝ) := X.cons t a.D.o

lemma center_shift (n : ℤ) (t : ℝ) :
    a.center (t+n*a.s.L) = a.j.echo n (a.center t) := by
  apply X.ext_tail
  · simp [center, Job.echo_time]
  · simp [center, Job.echo_tail]

lemma center_reg (t : ℝ) : CAt ⊤ a.center t :=
  contDiffAt_id.xcons contDiffAt_const

/-- Rescaled conormal. -/
def q (x : Pt) := a.d x • grad4 a.φ (a.χ x)
end

namespace Deep

variable (h : a.Deep z)
include h

lemma all : Ev (a.At z) := h.rigmem.mono point

lemma input : Ev (X.tail z ∈ a.v.patch a.i a.W ∧ z 0 ≤ a.b.hi) :=
  h.all.mono fun hz => ⟨hz.tailMem, hz.leHi⟩

lemma early_x : Follows (a.χ z 0) atBot := by
  simpa only [a.v.fly_time] using h.early

lemma tube : Ev (a.χ z ∈ a.b.tube a.G a.W) :=
  h.all.mono fun hz => a.sound.fly_tube le_rfl hz.tailMem hz.leHi

variable [c.Ready]

lemma cv_d : Cv (a.d z) 0 :=
  Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right _ (-0) h.early).const_mul_atBot
    a.good.pos)

lemma small : Cv (a.ε z) 0 := by
  simpa only [Real.zero_rpow (Wind.bonusPos c).ne'] using
    h.cv_d.rpow_const (p := bonus c) (.inr (Wind.bonusPos c).le)

lemma absorb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℋ Pt} {f f' : ℋ (Pt → F)} (hf : Jets x (a.ε z) (f - f')) (hg : Jets x 1 f') :
    Jets x 1 f :=
  ((hf.mono h.small.dom).add hg).congr (Ev.all (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma gain {r : ℝ} (hr : bonus c ≤ r) : ordinary.Dom (a.d z ^ r) (a.ε z) := by
  refine .of_le ((h.cv_d.ev (ge_mem_nhds zero_lt_one)).mono fun hd => ?_)
  have hp : 0 < a.d z := depth_pos ..
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact (Real.rpow_le_rpow_of_exponent_ge hp hd hr).trans (le_abs_self _)

lemma send : Jets z (a.ε z) (a.Y - id) :=
  (a.sound.send_error a.deck h.input).mono (h.gain a.sail_bonus)

lemma Y_cv : Cv (X.tail (a.Y z)) h.ζ := by
  refine perturb h.spatial ?_
  exact (h.send.val.clm (X.tailL 3)).cv_zero h.small

lemma Y_drift : ordinary.Drift ⊤ a.Y z 1 1 := by
  have hy := ((h.send.mono h.small.dom).drift.add Gauge.Drift.id)
  simpa only [Pi.sub_apply, id_eq, sub_add_cancel] using hy

lemma Y_spatial : Jets z 1 (X.tail ∘ a.Y) :=
  (h.Y_drift.clm (X.tailL 3)).sym h.Y_cv.dom

lemma off_axis : Jets z (a.ε z) (fun y => a.χ y - a.center (y 0)) := by
  apply Gauge.Sym.pi
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [Pi.sub_apply, a.v.fly_time, center, X.cons_zero, sub_self]
    exact .const .zero
  | succ i =>
    refine (times' ((a.d_pow z (wt a.D.b i)).mono (h.gain (a.wt_bonus i)))
      (h.Y_spatial.apply i)).congr ?_
    refine Ev.all (.of_forall fun y => ?_)
    dsimp only
    rw [← a.comov_Y y]
    unfold comov center d
    rw [Pi.sub_apply, ← X.tail_apply (com _ _ _ _), tail_com, X.cons_succ, Pi.add_apply,
      add_sub_cancel_left, a.Y_time]
    rfl

omit [c.Ready] in
lemma center_cv : Cv (a.j.echo h.n (a.center (z 0))) (a.center h.τ) := by
  simpa only [center_shift] using h.shift.post (a.center_reg _).continuousAt

lemma shifted_gap : Jets z (a.ε z)
    (fun y => a.j.echo h.n (a.χ y) - a.j.echo h.n (a.center (y 0))) := by
  simpa only [Job.echo, add_sub_add_right_eq_sub] using h.off_axis

lemma event_cv : Cv (a.j.echo h.n (a.χ z)) (a.center h.τ) :=
  perturb h.center_cv (h.shifted_gap.val.cv_zero h.small)
end Deep

/-! ### The metric and time speed -/

variable [c.Ready]

section
open scoped Source.Config
variable (a)

lemma charts : a.B.Charts ⊤ := a.deck.play_charts

lemma lab_reg {x} (hx : x ∈ a.D.wedge) : CAt 2 a.B.g (a.B.phi x) := by
  have h : a.B.Solves := a.deck.host.solves
  exact (h.reg.g _ ⟨x, ⟨hx, trivial⟩, rfl⟩).lower (by budget c [])

lemma metric_reg {x} (hx : x ∈ a.D.wedge) : CAt 2 a.g x :=
  cAt_pullTen ((a.charts.phi_reg x).lower le_top) (a.lab_reg hx)

omit [c.Ready] in
lemma center_wedge (t : ℝ) : a.center t ∈ a.D.wedge := a.deck.sound.axis_mem_wedge _

lemma metric_periodic (n : ℤ) (x : Pt) : a.g (a.j.echo n x) = a.g x :=
  a.deck.pull_periodic.int_mul n x

end

section
variable (a)
def principal (ζ : X 3) := pd 0 a.σ.limit ζ • axis Pt 1
end

namespace Deep
variable (h : a.Deep z)
include h

def limitG := a.g (a.center h.τ)

lemma temporal : Temporal (unpack h.limitG) := a.deck.temporal (a.center_wedge _)
lemma det : Raw.det h.limitG ≠ 0 := h.temporal.lorentz.det

lemma metric_cv : Cv (a.g (a.χ z)) h.limitG :=
  (h.event_cv.post (a.metric_reg (a.center_wedge _)).continuousAt).congr_ev
    (Ev.all (a.metric_periodic h.n _))

lemma metric : Jets z 1 (a.g ∘ a.χ) :=
  (smooth_metric_deck (j := a.j) a.deck a.deck.pull.smooth
    (h.all.mono fun hz => ⟨hz.arena, trivial⟩)).comp (a.sound.fly_fits a.deck h.input)

def L := pd 0 a.σ.limit h.ζ
def limitQ := a.principal h.ζ

omit [c.Ready] in
lemma L_pos : 0 < h.L := (a.sound.sail a.i).positive _ h.patch

omit [c.Ready] in
lemma principal_reg : CAt ⊤ a.principal h.ζ :=
  ((a.sound.limit_reg h.patch).pd 0 le_top).smul contDiffAt_const

lemma q_error : Jets z (a.ε z) (a.q - a.principal ∘ X.tail) :=
  (a.sound.fly_phase a.deck (h.input.mono fun hz => hz.1) h.early).mono
    (h.gain a.sail_bonus)

lemma q_cv : Cv (a.q z) h.limitQ :=
  perturb (h.spatial.post h.principal_reg.continuousAt) (h.q_error.val.cv_zero h.small)

lemma q_bd : Jets z 1 a.q :=
  h.absorb h.q_error (spatial_drift.post_smooth_cv h.spatial h.principal_reg)

omit [c.Ready] in
lemma q_ne : h.limitQ ≠ 0 :=
  smul_ne_zero h.L_pos.ne' (fun e => one_ne_zero (congrFun e 1))

omit [c.Ready] in
lemma null : Ev (Raw.bil (invTen (a.g (a.χ z))) (a.q z) (a.q z) = 0) := by
  refine h.all.mono fun hz => ?_
  change Mat.bil _ (_ • _) (_ • _) = 0
  rw [Mat.bil_smul_left, Mat.bil_smul_right, show Mat.bil _ _ _ = _ from hz.null, smul_zero, smul_zero]

private lemma smooth_inv :
    CAt ⊤ (fun p : Ten ℝ × Pt => invTen p.1) (h.limitG, h.limitQ) :=
  (invTen_cAt h.det).chain (f := Prod.fst) contDiffAt_fst

lemma null_limit : Raw.bil (invTen h.limitG) h.limitQ h.limitQ = 0 := by
  have hs : CAt ⊤ (fun p : Ten ℝ × Pt => Raw.bil (invTen p.1) p.2 p.2)
      (h.limitG, h.limitQ) := by
    polysmooth
    exact h.smooth_inv
  exact (Cv.post (h.metric_cv.prodMk_nhds h.q_cv) hs.continuousAt).mem_closed
    (isClosed_singleton (x := 0)) h.null

lemma transverse : Raw.mv (invTen h.limitG) h.limitQ 0 ≠ 0 := by
  intro he
  have hh := h.temporal.neg
  have hl := h.temporal.lorentz.inv
  rw [← invTen_unpack] at hh hl
  refine (hl.pos hh h.q_ne ?_).ne' h.null_limit
  rw [Mat.bil_eq_dot]
  rw [dtCov, single_dotProduct, one_mul]
  exact he

private lemma backspeed_reg :
    CAt ⊤ (fun p : Ten ℝ × Pt => (2 * Raw.mv (invTen p.1) p.2 0)⁻¹) (h.limitG, h.limitQ) := by
  refine ContDiffAt.inv ?_ (mul_ne_zero (by norm_num) h.transverse)
  change CAt ⊤ _ _
  polysmooth
  exact h.smooth_inv

lemma backswing : Jets z (a.d z) (fun y => (a.speed y)⁻¹) := by
  have hd := (h.metric.prodMk h.q_bd).drift.post_smooth_cv
    (h.metric_cv.prodMk_nhds h.q_cv) h.backspeed_reg
  have ht : Jets z (a.d z) a.d := by simpa using a.d_pow z 1
  refine (times' ht hd).congr (Ev.all (.of_forall ?_))
  intro y
  change (a.speed y)⁻¹ = a.d y * (2 * Mat.mv _ (_ • _) 0)⁻¹
  rw [Mat.mv_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm 2, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (show a.d y ≠ 0 from depth_ne _ _ _), one_mul]
  rfl

end Deep

omit [c.Ready] in
lemma d_limit {y : Pt} (hc : Cv z y) : Cv (a.d z) (a.d y) :=
  (hc.post (continuous_apply 0).continuousAt).post (depth_reg _ _ _ trivial).continuousAt

omit [c.Ready] in
lemma deep (hz : Ev (z ∈ a.rig)) (hd : Cv (a.d z) 0) : Nonempty (a.Deep z) := by
  refine (dichotomy hz).resolve_left ?_
  rintro ⟨_, _, hy⟩
  exact depth_ne _ _ _ (tendsto_nhds_unique (d_limit hy) hd)

lemma sweep_inv (hz : Ev (z ∈ a.rig)) :
    Jets z (a.d z) (fun y => (a.speed y)⁻¹) := by
  rcases dichotomy hz with ⟨y, hy, hc⟩ | ⟨⟨h⟩⟩
  · have h := point hy
    exact (CvJet.fixed (h.speed_reg.inv h.ne) hc).sym.mono
      (Cv.lower_dom (d_limit hc) (depth_ne _ _ _))
  · exact h.backswing

private lemma metric_pair (hz : Ev (z ∈ a.rig)) :
    ∃ u, Raw.det u ≠ 0 ∧ Cv (a.g (a.χ z)) u ∧ Jets z 1 (a.g ∘ a.χ) := by
  rcases dichotomy hz with ⟨y, hy, hc⟩ | ⟨⟨h⟩⟩
  · have h := point hy
    have hp := CvJet.fixed (h.metric.chain h.flyCat) hc
    exact ⟨_, h.det, hp.val, hp.sym⟩
  · exact ⟨_, h.det, h.metric_cv, h.metric⟩

lemma inverse (hz : Ev (z ∈ a.rig)) : ordinary.Dom (invTen (a.g (a.χ z))) 1 := by
  obtain ⟨_, hd, hc, _⟩ := metric_pair hz
  exact (hc.post (invTen_cAt hd).continuousAt).dom

lemma det_inv (hz : Ev (z ∈ a.rig)) :
    Jets z 1 (fun y => (Raw.det (a.g (a.χ y)))⁻¹) := by
  obtain ⟨u, hd, hc, hg⟩ := metric_pair hz
  have hu : CAt ⊤ unpack u := by polysmooth
  exact hg.drift.post_smooth_cv (f := fun x => (Raw.det x)⁻¹) hc (hu.det.inv hd)

/-! ### Sliding frame -/

section
variable (a)

/-- Lab to aligned. -/
def J (x : Pt) : Endom := (pullSym (jac a.B.phi x)).toContinuousLinearMap
def K (x : Pt) : Endom := (pullSym (jac a.B.phi x).inv).toContinuousLinearMap

abbrev J₀ := a.J ∘ a.center
abbrev K₀ := a.K ∘ a.center
abbrev J₁ := a.J ∘ a.χ
abbrev K₁ := a.K ∘ a.χ

lemma chart_reg (x : Pt) : CAt ⊤ (jac a.B.phi) x :=
  jac_reg (a.charts.phi_reg _)

lemma chart_det (x : Pt) : (jac a.B.phi x).det ≠ 0 :=
  (a.charts.phi_det le_top _).ne'

lemma left (x : Pt) (v : Ten ℝ) : a.K x (a.J x v) = v := pullSym_inv (a.chart_det x) v

lemma right (x : Pt) (v : Ten ℝ) : a.J x (a.K x v) = v := by
  change pullSym _ (pullSym _ v) = _
  rw [← pullSym_mm, Mat.inv_mm_self (a.chart_det x), pullSym_one]

lemma J_reg (x : Pt) : CAt ⊤ a.J x :=
  (a.chart_reg x).pullSym

lemma K_reg (x : Pt) : CAt ⊤ a.K x :=
  ((a.chart_reg _).matInv (a.chart_det x)).pullSym

lemma chart_echo (n : ℤ) (x : Pt) : jac a.B.phi (a.j.echo n x) = jac a.B.phi x :=
  jac_of_shift (a.charts.phi_shift n) x

lemma J_echo (n : ℤ) (x : Pt) : a.J (a.j.echo n x) = a.J x := by
  unfold J; rw [a.chart_echo]
lemma K_echo (n : ℤ) (x : Pt) : a.K (a.j.echo n x) = a.K x := by
  unfold K; rw [a.chart_echo]

omit [c.Ready] in
lemma periodic_jets {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (hf : ∀ t, CAt ⊤ f t)
    (hp : ∀ (n : ℤ) t, f (t + n * a.s.L) = f t) (t : ℋ ℝ) : Jets t 1 f := by
  obtain ⟨n, τ, hτ⟩ := a.reduce t
  exact (CvJet.fixed (hf τ) hτ).sym.translate.congr (Ev.all (.of_forall fun _ => (hp n _).symm))

lemma J₀_reg (t : ℝ) : CAt ⊤ a.J₀ t := (a.J_reg _).chain (a.center_reg t)
lemma K₀_reg (t : ℝ) : CAt ⊤ a.K₀ t := (a.K_reg _).chain (a.center_reg t)

lemma J₀_bd (t : ℋ ℝ) : Jets t 1 a.J₀ :=
  a.periodic_jets _ a.J₀_reg (fun n t => (congrArg a.J (a.center_shift n t)).trans (a.J_echo ..)) t

lemma K₀_bd (t : ℋ ℝ) : Jets t 1 a.K₀ :=
  a.periodic_jets _ a.K₀_reg (fun n t => (congrArg a.K (a.center_shift n t)).trans (a.K_echo ..)) t
end

namespace Deep
variable (h : a.Deep z)
include h

omit [c.Ready] in
private lemma travel :
    Jets z 1 (fun y => a.j.echo h.n (a.center (y 0))) :=
  (((Gauge.Drift.id.apply 0).add (.const _)).post_smooth_cv h.shift
    (a.center_reg _)).congr (Ev.all (.of_forall fun _ => (a.center_shift ..).symm))

lemma compare {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : Pt → F) (hf : ∀ x, CAt ⊤ f x) (hp : ∀ n x, f (a.j.echo n x) = f x) :
    Jets z (a.ε z) (f ∘ a.χ - f ∘ a.center ∘ head) := by
  have hb := h.absorb h.shifted_gap h.travel
  have ha := h.shifted_gap.compare_cv hb.drift h.travel.drift h.event_cv h.center_cv (hf _)
  simpa only [hp] using! ha

lemma J_error : Jets z (a.ε z) (a.J₁ - a.J₀ ∘ head) :=
  h.compare _ a.J_reg a.J_echo

lemma K_error : Jets z (a.ε z) (a.K₁ - a.K₀ ∘ head) :=
  h.compare _ a.K_reg a.K_echo

lemma J₁_bd : Jets z 1 a.J₁ :=
  h.absorb h.J_error ((a.J₀_bd (head z)).comp head_fit)
lemma K₁_bd : Jets z 1 a.K₁ :=
  h.absorb h.K_error ((a.K₀_bd (head z)).comp head_fit)
end Deep

/-! ### The optical function in comoving coordinates -/

section
variable (a)
def optical := a.φ ∘ a.comov
def ω := pd 1 a.optical ∘ a.Y
end

omit [c.Ready] in
lemma At.ω_eq {y : Pt} (h : a.At y) : a.ω y = a.q y 1 := by
  have hp : CAt ⊤ a.φ (a.comov (a.Y y)) := by rw [a.comov_Y]; exact h.phase
  have hm : CAt ⊤ a.comov (a.Y y) := com_reg _ _ _ _
  have he : a.ω y = fderiv ℝ a.φ (a.comov (a.Y y)) (pd 1 a.comov (a.Y y)) :=
    pd_of 1 ((hp.diff le_top).hasFDerivAt.comp _ (hm.diff le_top).hasFDerivAt)
  have hu : pd 1 a.comov (a.Y y) = a.d y • axis Pt 1 := by
    refine (pd_com_succ _ _ _ _ 0).trans ?_
    rw [a.Y_time, show wt a.D.b 0 = 1 from rfl, Real.rpow_one]
    ext i
    simp [axis_pi, Pi.single_apply, d]
  rw [he, a.comov_Y, hu, map_smul]
  rfl

namespace Deep
variable (h : a.Deep z)
include h

lemma optical_error : Jets (a.Y z) (a.ε z) (a.optical - a.σ.limit ∘ X.tail) :=
  (a.sound.early_phase a.deck h.tube h.early_x).mono (h.gain a.sail_bonus)

lemma optical : Jets (a.Y z) 1 a.optical := by
  have hu := spatial_drift.post_smooth_cv h.Y_cv (a.sound.limit_reg h.patch)
  exact h.absorb h.optical_error hu

lemma ω_bd : Jets z 1 a.ω := (diff 1 h.optical).comp h.Y_drift.fits_one

lemma ω_cv : Cv (a.ω z) h.L := by
  have hc : Cv (a.q z 1) (h.limitQ 1) := h.q_cv.post (continuous_apply _).continuousAt
  have he : h.limitQ 1 = h.L := mul_one _
  rw [← he]
  exact hc.congr_ev (h.all.mono fun hy => hy.ω_eq.symm)

lemma mixed : Jets z (a.ε z) (pd 1 (pd 0 a.optical) ∘ a.Y) := by
  suffices he : Jets (a.Y z) (a.ε z) (pd 0 a.optical) from
    (diff 1 he).comp h.Y_drift.fits_one
  -- The spatial limit profile dropped by ∂ₜ.
  refine (diff 0 h.optical_error).congr (((h.optical.uc.ev_one le_top).and
    (h.optical_error.uc.ev_one le_top)).mono ?_)
  rintro inst ⟨hp, he⟩
  filter_upwards [hp.eventually (by simp), he.eventually (by simp)] with y hy hy'
  have hp' := (CAt.diff1 hy).along_path (X.hasDerivAt_time ..) (X.cons_tail y)
  have he' := (CAt.diff1 hy').along_path (X.hasDerivAt_time ..) (X.cons_tail y)
  simp only [Pi.sub_apply, Function.comp_apply, X.tail_cons] at he'
  exact (hp'.sub_const _).unique he'

end Deep
end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Clock
