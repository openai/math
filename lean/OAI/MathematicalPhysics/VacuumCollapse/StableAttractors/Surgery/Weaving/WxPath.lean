module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving.WxRay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Retarded transport solves used in WKB iteration

We always solve along the original coordinates. We keep the darkness on
the lateral and launch sides and preserve radial support by the strictly
inward property on the seam collar. For the rapidly oscillating
correction we trim off the terminal end where our decaying amplitude
has become negligible.

Plan:
* Transport recipes `glide` (phase), `ringOut` (fast, trimmed).
* Bounds, equations and support properties. `Halt` means support at
  radius ≤ stop; `Rest` adds darkness near sides. Via `preserve`, support
  is preserved even for germs at faces.
* Circle primitive and grand iteration `nextCloth`. Cue words:
  `hum` mean of song error; `tone` phase correction; `pluck` angular
  primitive with negative sign (source for fast solve);
  `voice` transport diagnostic on its angular derivative.
* `Pass.trial` and `Trial.improve`: gain a small factor (power of frequency),
  hence `Start.iterate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Dominance

open Set _root_.Filter
open scoped Topology

open Cyl ER Robust.Train

open scoped Matrix Matrix.Norms.Elementwise
open Loom
open Gauge (Drift)

private lemma silence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (h : ∀ u ∈ uIcc a b, f u = 0) : (∫ u in a..b, f u) = 0 :=
  (intervalIntegral.integral_congr h).trans intervalIntegral.integral_zero

private lemma OK.run {K : Scale} {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {x : ℋ E} {a w : ℋ ℝ} {b : ℋ (E → ℝ)} {f : ℋ (E × ℝ → F)}
    (hb : OK K (fun y => b y-a) x 1)
    (h : ∀ u : ℋ ℝ, Ev (u ∈ uIcc a (b x)) → OK K f (x, u) w) :
    OK K (fun y => ∫ u in a..b y, f (y, u)) x w := by
  have hd : K.g.Drift ⊤ b x (fun _ => 1) 1 := by
    simpa using hb.drift.add (.const a)
  exact Gauge.sym_integral_end hd .refl (by dominance) hb.val h

namespace Loom

abbrev launch (t : Tube) := t.lo 0
abbrev now (x : X 4) := x 0
def tag (t : Tube) (x : X 4) := (t.coord x).tail
def past (t : Tube) (x : X 4) := path t (tag t x)

/-- The part of a ray before a given point. -/
abbrev before (t : Tube) (x : X 4) := uIcc (launch t) (now x)

def boost (l : Loom) (t : Tube) (x : X 4) :=
  normalizer (l.g x) * l.lapse t x

/-- Solve the phase equation. -/
def glide (l : Loom) (t : Tube) (f : ScalF) (x : X 4) :=
  ∫ u in launch t..now x, l.boost t (past t x u) * f (past t x u)

/-- Before terminal trimming. -/
def forward (l : Loom) (t : Tube) (f : Field.Air) (z : X 4 × ℝ) :=
  ∫ u in launch t..now z.1,
    Ode.prop (l.field t (tag t z.1)) u (now z.1)
      (l.lapse t (past t z.1 u) • f (past t z.1 u, z.2))

def taper (t : Tube) (x : X 4) :=
  Real.smoothTransition (2 * ((t.hi 0 - 0.5) - now x))

def ringOut (l : Loom) (t : Tube) (f : Field.Air) : Field.Air :=
  fun z => taper t z.1 • l.forward t f z

variable {l : Loom} {t : Tube} {x : X 4} {u : ℝ}

namespace Site

variable (h : l.Site t x)
include h

lemma seat : X.cons (now x) (tag t x) = t.coord x := by
  unfold tag now
  rw [← h.coord_time, X.cons_tail]

lemma center : past t x (now x) = x := by unfold past path; rw [h.seat, h.visit]

lemma path_deriv : HasDerivAt (past t x) (l.vel t x) (now x) := by
  rw [← h.tangent, ← h.seat]
  exact DifferentiableAt.along_time (by rw [h.seat]; exact h.pdiff)

lemma path_tag : ∀ᶠ u in 𝓝 (now x), tag t (past t x u) = tag t x := by
  have hd := (X.hasDerivAt_time (now x) (tag t x)).continuousAt
  have hl := h.left
  rw [← h.seat] at hl
  filter_upwards [hd.eventually hl] with u hu
  change t.coord (past t x u) = _ at hu
  simpa using! (congrArg X.tail hu)

lemma now_past (u) : now (past t x u) = u := h.time _

lemma cov_vel : l.cov t x = l.rate t x • l.vel t x :=
  (smul_inv_smul₀ h.rate_ne _).symm

lemma light (η : ScalF) :
    normalizer (l.g x) * l.light t η x =
      (2 * l.rate t x) * fderiv ℝ η x (l.vel t x) := by
  have he : (l.wave.prin x).ell = normalizer (l.g x) • uu (l.g x) :=
    optic_eq (j := l.raw l.g x) h.temporal.self_of_nhds
  rw [Loom.light, mul_left_comm, ← smul_eq_mul (normalizer _), ← Mat.smul_bil, ← he, Mat.bil_eq_dot]
  change 2 * (Wave.phaseCov η x ⬝ᵥ l.cov t x) = _
  rw [h.cov_vel, dotProduct_smul, mul_assoc, fderiv_eq_sum (ι := Fin 4), dotProduct_comm]
  rfl

lemma glide_eq (f : ScalF) (hd : DifferentiableAt ℝ (l.glide t f) x)
    (hf : ∀ u ∈ before t x, CAt 0 (fun v => l.boost t (past t x v) * f (past t x v)) u) :
    l.light t (l.glide t f) x = f x := by
  have hv := integral_hasDerivAt hf
  have hu := (hd.along_path h.path_deriv h.center).unique (hv.congr_of_eventuallyEq (by
    filter_upwards [h.path_tag] with u hu
    simp only [glide, h.now_past]
    rw [show past t (past t x u) = past t x from congrArg (path t) hu]))
  rw [h.center] at hu
  apply mul_left_cancel₀ (normalizer_ne h.temporal.self_of_nhds)
  rw [h.light, hu, boost, lapse]
  field_simp [h.rate_ne]

lemma carry_of_deriv {V : Field.Air} {z : ℝ} {w : Ten ℝ}
    (hd : fderiv ℝ V (x, z) (l.vel t x, 0) =
      action (l.motor t x) (V (x, z)) + l.lapse t x • w) :
    l.carry t V (x, z) = w := by
  let A := action (weight (l.raw l.g x) (angleJet (t.lab 0) x)) (V (x, z))
  have hv : (l.cov t x, (0:ℝ)) = l.rate t x • (l.vel t x, (0:ℝ)) :=
    Prod.ext h.cov_vel (smul_zero _).symm
  have hj : ∑ i, l.cov t x i • pd (xword i) V (x, z) =
      fderiv ℝ V (x, z) (l.cov t x, 0) := by
    rw [fderiv_eq_sum, Fintype.sum_sum_type]
    symm
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun i _ => ?_))
    exact zero_smul ℝ _
  change (2:ℝ) • (∑ i, l.cov t x i • pd (xword i) V (x, z)) + A = w
  rw [hj, hv, map_smul, hd, Loom.motor, map_smul, smul_apply, smul_smul]
  change (2 * _) • (-_ • A + _) + A = w
  rw [neg_smul, smul_add, smul_neg, smul_smul, smul_smul, lapse,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) h.rate_ne), one_smul, one_smul]
  abel

private lemma forward_eq (f : Field.Air) (z : ℝ) (hs : launch t < now x)
    (hd : DifferentiableAt ℝ (l.forward t f) (x, z))
    (hc : Ode.Coeff (l.field t (tag t x)) (launch t) (now x))
    (hf : ContinuousOn (fun u => l.lapse t (past t x u) • f (past t x u, z)) (before t x)) :
    l.carry t (l.forward t f) (x, z) = f (x, z) := by
  have dv : HasDerivAt (fun u => l.forward t f (past t x u, z))
      (fderiv ℝ (l.forward t f) (x, z) (l.vel t x, 0)) (now x) :=
    hd.along_path (h.path_deriv.prodMk (hasDerivAt_const _ z)) (Prod.ext h.center rfl)
  have dm := hc.duhamel_hasDerivWithinAt hf 0 _ right_mem_uIcc
  simp only [map_zero, zero_add, h.center] at dm
  have dd := dm.congr_of_eventuallyEq_of_mem
    (show (fun u => l.forward t f (past t x u, z)) =ᶠ[_] _ from by
      filter_upwards [mem_nhdsWithin_of_mem_nhds h.path_tag] with v hv
      simp only [forward, h.now_past, hv,
        show past t (past t x v) = past t x from congrArg (path t) hv])
    right_mem_uIcc
  have he := (uniqueDiffOn_uIcc hs.ne _ right_mem_uIcc).eq_deriv _ dv.hasDerivWithinAt dd
  apply h.carry_of_deriv
  rw [he, field]
  rw [show path t (tag t x) (now x) = x from h.center]
  rfl

end Site

def border (l : Loom) (t : Tube) (x : X 4) : Prop :=
  ¬ t.margin x l.H⁻¹ ∨ l.stop < rad x

def Halt (l : Loom) (t : Tube) (g : ScalF) : Prop :=
  ∀ x ∈ t.image, l.stop < rad x → g =ᶠ[𝓝 x] 0

structure Rest (l : Loom) (t : Tube) (f : Field.Air) : Prop where
  loops : Loops f
  dark : ∀ x ∈ t.image, l.border t x → Dark f x

namespace Tile

variable (h : l.Tile t) (hx : x ∈ t.image)
include h hx

lemma seat' : X.cons (now x) (tag t x) = t.coord x := by
  have he : t.param (t.coord x) = x := (h.right x hx).self_of_nhds
  have ht : now x = t.coord x 0 := by simpa [he] using h.time' (t.coord x)
  rw [ht, tag, X.cons_tail]

lemma port : past t x (now x) = x := by
  rw [past, path, h.seat' hx]
  exact (h.right x hx).self_of_nhds

lemma deck : X.cons (now x) (tag t x) ∈ t.box := by
  rw [h.seat' hx]
  obtain ⟨y, hy, rfl⟩ := hx
  rwa [h.left hy]

lemma earlier (hu : u ∈ before t x) : u ∈ Icc (launch t) (now x) := by
  rwa [before, uIcc_of_le (h.times hx).1] at hu

lemma bay (hu : u ∈ before t x) : X.cons u (tag t x) ∈ t.box :=
  in_box (h.deck hx) (h.earlier hx hu)

lemma was (hu : u ∈ before t x) : past t x u ∈ t.image :=
  ⟨_, h.bay hx hu, rfl⟩

lemma exterior (a : l.Board) (hr : l.stop < rad x) (hu : u ∈ before t x) :
    l.stop < rad (past t x u) :=
  h.past_stop a (h.deck hx) (h.earlier hx hu) (by
    change _ < rad (past t x _)
    rwa [h.port hx])

lemma border (a : l.Board) (hb : l.border t x) (hu : u ∈ before t x) :
    l.border t (past t x u) := by
  rcases hb with hn|hr
  · left
    intro he
    apply hn
    intro i
    have hc := h.left (h.bay hx hu)
    change t.coord (past t x u) = _ at hc
    simpa [Tube.lab, hc, tag] using! he i
  · exact .inr (h.exterior hx a hr hu)

lemma past_cont (hu : u ∈ before t x) :
    ContinuousAt (Function.uncurry (past t)) (x, u) := by
  exact ContinuousAt.comp (g := t.param) (f := fun z : X 4 × ℝ => X.cons z.2 (tag t z.1))
    (h.param _ (h.bay hx hu)).smooth.continuousAt
    (continuousAt_snd.xcons
      (ContinuousAt.comp (g := tag t) (f := Prod.fst) (x := (x, u))
        (h.coord x hx).smooth.continuousAt.xtail continuousAt_fst))

lemma preserve {P : X 4 → Prop} (hp : ∀ u ∈ before t x, ∀ᶠ y in 𝓝 (past t x u), P y) :
    ∀ᶠ z in 𝓝 x, ∀ u ∈ before t z, P (past t z u) :=
  eventually_all_uIcc continuousAt_const (continuous_apply _).continuousAt
    (fun u hu => (h.past_cont hx hu).eventually (hp u hu))

lemma hem' (a : l.Board) (he : l.hem t x) :
    l.border t x ∨ t.hi 0 - 0.25 ≤ now x := by
  rcases he with he|he|he
  · left; right
    unfold stop; linarith [a.dpos, h.start x hx he]
  · right; exact he
  · left; left; exact he

end Tile

lemma Halt.glide {g} (hg : l.Halt t g) (h : l.Tile t) (a : l.Board) :
    l.Halt t (l.glide t g) := by
  intro x hx hr
  filter_upwards [h.preserve hx (P := fun y => g y = 0)
    (fun _ hu => hg _ (h.was hx hu) (h.exterior hx a hr hu))] with z hz
  exact silence (by intro u hu; simp [hz u hu])

lemma Rest.ring (a : l.Board) (h : l.Tile t) {f} (hf : l.Rest t f) :
    l.Rest t (l.ringOut t f) := by
  constructor
  · intro x z
    simp only [ringOut, forward, hf.loops _ z]
  intro x hx hb
  filter_upwards [h.preserve hx (P := fun y => ∀ z, f (y, z) = 0)
    (fun _ hu => hf.dark _ (h.was hx hu) (h.border hx a hb hu))] with y hy z
  rw [ringOut, forward, silence, smul_zero]
  intro u hu; simp [hy u hu]

lemma Rest.hem (a : l.Board) (h : l.Tile t) {f} (hf : l.Rest t f)
    (hx : x ∈ t.image) (he : l.hem t x) : Dark (l.ringOut t f) x := by
  rcases h.hem' hx a he with hb|he'
  · exact (hf.ring a h).dark x hx hb
  have hv : t.hi 0 - 0.5 < now x := by linarith
  filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hv)] with y hy z
  have he : taper t y = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    change _ < now y at hy
    linarith
  simp [ringOut, he]

lemma carry_congr {f g : Field.Air} {z : X 4 × ℝ}
    (he : f =ᶠ[𝓝 z] g) : l.carry t f z = l.carry t g z := by
  simp only [carry, he.self_of_nhds, pd, he.fderiv_eq]

lemma carry_zero {f : Field.Air} {z : X 4 × ℝ}
    (he : f =ᶠ[𝓝 z] 0) : l.carry t f z = 0 := by
  rw [carry_congr he]
  simp [carry, lead, pd]

lemma ring_forward {f : Field.Air} {z : X 4 × ℝ} (hu : now z.1 < t.hi 0 - 1) :
    l.ringOut t f =ᶠ[𝓝 z] l.forward t f := by
  have hc : Continuous (now ∘ @Prod.fst _ ℝ) := (continuous_apply _).comp continuous_fst
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hu)] with y hy
  change now y.1 < _ at hy
  rw [ringOut, taper, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

end Loom

variable {K : Scale} {l : ℋ Loom} {t : ℋ Tube} {x : ℋ (X 4)} {u : ℋ ℝ}

namespace Rich

variable (h : Rich l K)
include h

lemma bay (hx : Here l t x) (hu : Ev (u ∈ before t x)) :
    There l t (X.cons u (tag t x)) := by
  refine ⟨hx.tile, ?_⟩
  evt [h.tile hx.tile, hx.image, hu] with h hx hu; exact h.bay hx hu

lemma span (hx : Here l t x) (hu : Ev (u ∈ before t x)) :
    Span l t (tag t x) u (now x) := by
  refine ⟨?_, h.bay hx hu, h.bay hx (Ev.all right_mem_uIcc)⟩
  evt [h.tile hx.tile, hx.image, hu] with h hx hu; exact (h.earlier hx hu).2

lemma age (hx : Here l t x) : OK K (fun y => now y - launch t) x 1 :=
  ((OK.identity (h.here_bd hx)).app 0).sub
    (OK.const (h.time_bd (h.bay hx (Ev.all left_mem_uIcc))))

lemma tag_ok (hx : Here l t x) : OK K (tag t) x 1 :=
  (h.coord hx).clm (X.tailL 3)

lemma past_ok (hx : Here l t x) (hu : Ev (u ∈ before t x)) :
    OK K (Function.uncurry (past t)) (x, u) 1 :=
  (OK.compose (cons_map Drift.id.snd
    (OK.pullL (z := (x, u)) (h.tag_ok hx)).drift) (h.param' (h.bay hx hu)) :)

variable {g : ℋ ScalF} {w : ℋ ℝ} (hg : ∀ {x : ℋ (X 4)}, Here l t x → OK K g x w)
include hg

private lemma glide_int (hx : Here l t x) (hu : Ev (u ∈ before t x)) :
    OK K (fun z => l.boost t (past t z.1 z.2) * g (past t z.1 z.2)) (x, u) w := by
  have hv : Here l t (past t x u) := (h.bay hx hu).here
  have ha := ((h.base _ (h.on hv)).normer (h.adm (h.on hv))).mulL (h.lapse_ok hv)
  exact (OK.compose (h.past_ok hx hu).drift (ha.mulL (hg hv)) :)

lemma glide (hx : Here l t x) : OK K (l.glide t g) x w :=
  OK.run (h.age hx) (fun _ hu => h.glide_int hg hx hu)

lemma glide_eq (hx : Here l t x) : Ev (l.light t (l.glide t g) =ᶠ[𝓝 x] g) := by
  let F : ℋ (X 4 × ℝ → ℝ) := fun z => l.boost t (past t z.1 z.2) * g (past t z.1 z.2)
  have hF : Ev (∀ u ∈ before t x, CAt 0 F (x, u)) :=
    Ev.forall_imp.mpr fun _ hu => (h.glide_int hg hx hu).cat 0
  evt [h.site hx, (h.glide hg hx).cat 1, hF] with hs hd hF
  have hnear : ∀ᶠ y in 𝓝 x, ∀ u ∈ before t y, CAt 0 F (y, u) :=
    eventually_all_uIcc continuousAt_const (continuous_apply _).continuousAt
      (fun u hu => (hF u hu).eventually (by decide))
  filter_upwards [hs.near, hd.eventually (by decide), hnear] with y hs hd hf
  exact hs.glide_eq g (hd.differentiableAt (by decide))
    (fun u hu => (hf u hu).comp (f := fun v => (y, v)) _ (by fun_prop))

end Rich

abbrev AirOK (l : ℋ Loom) (K : Scale) (t : ℋ Tube) (f : ℋ Field.Air) (w : ℋ ScalF) :=
  ∀ z : ℋ (X 4 × ℝ), Here l t z.1 → OK K f z (w z.1)

namespace Rich
variable (h : Rich l K) {f : ℋ Field.Air} {w : ℋ ℝ} {z : ℋ (X 4 × ℝ)}
include h

omit h in
lemma taper_ok : OK K (taper t) x 1 :=
  Drift.smoothTransition <|
    ((Drift.const _).sub (Drift.id.apply 0)).smul_const (Gauge.Dom.const (2:ℝ))

/-- Duhamel in OK with a general weight compatible with the decay rate. -/
private lemma advect {w : ℋ ScalF} (hf : AirOK l K t f w)
    (hw : ∀ {x : ℋ (X 4)} {u : ℋ ℝ}, Here l t x → Ev (u ∈ before t x) →
      K.g.Dom (Real.exp (-0.9*(now x-u)) * w (past t x u)) (w x)) :
    AirOK l K t (l.forward t f) w := by
  intro z hx
  unfold Loom.forward
  refine OK.run (x := z) (F := Ten ℝ) (a := launch t) (b := fun z => now z.1) (f := fun p =>
    Ode.prop (l.field t (tag t p.1.1)) p.2 (now p.1.1)
      (l.lapse t (past t p.1.1 p.2) • f (past t p.1.1 p.2, p.1.2)))
    (OK.pullL (h.age hx)) (fun u hu => ?_)
  have hy : Here l t (past t z.1 u) := (h.bay hx hu).here
  have ht := OK.pullL (z := (z, u)) (OK.pullL (h.tag_ok hx))
  have hp := OK.compose (x := (z, u)) (Drift.id.fst.fst.prodMk Drift.id.snd) (h.past_ok hx hu)
  have hv := (OK.compose hp.drift (h.lapse_ok hy)).smulL
    (OK.compose (hp.drift.prodMk Drift.id.fst.snd) (hf _ hy))
  have hm := OK.compose (ht.drift.prodMk (Drift.id.snd.prodMk (Drift.id.fst.fst.apply 0)))
    (h.prop_ok (h.span hx hu))
  exact (hm.eval hv).mono (hw hx hu)

lemma forward (hf : AirOK l K t f (fun _ => w)) :
    AirOK l K t (l.forward t f) (fun _ => w) := by
  refine h.advect hf (fun {x} {u} hx hu => ?_)
  have hd : K.g.Dom (Real.exp (-0.9*(now x-u))) 1 := by
    refine Gauge.Dom.of_le ?_
    evt [(h.span hx hu).le] with he
    simpa [Real.exp_pos] using (Real.exp_le_one_iff.mpr (by linarith : -0.9*(now x-u) ≤ 0))
  dominance only [hd]

lemma ring (hf : AirOK l K t f (fun _ => w)) :
    AirOK l K t (l.ringOut t f) (fun _ => w) :=
  fun z hx => (OK.pullL taper_ok).smulL (h.forward hf z hx)

lemma ring_weight (hf : AirOK l K t f (fun x => w * wt t x)) :
    AirOK l K t (l.ringOut t f) (fun x => w * wt t x) := by
  refine fun z hx => (OK.pullL taper_ok).smulL (h.advect hf ?_ z hx)
  intro x u hx hu
  have hd : K.g.Dom (Real.exp (-0.9*(now x-u)) * wt t (past t x u)) (wt t x) := by
    refine Gauge.Dom.of_le ?_
    evt [(h.span hx hu).le, h.site hx] with he hs
    unfold wt
    rw [show past t x u 0 = u from hs.now_past u, ← Real.exp_add]
    rw [Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
    unfold now at *
    linarith
  dominance only [hd]

lemma forward_eq (hf : AirOK l K t f (fun _ => w)) (hx : Here l t x)
    (z : ℋ ℝ) (hs : Ev (launch t < now x)) :
    Ev (l.carry t (l.forward t f) (x, z) = f (x, z)) := by
  have hc := ((h.span hx (Ev.all left_mem_uIcc)).interval h).mono (·.coeff)
  have hg : Ev (ContinuousOn (fun u => l.lapse t (past t x u) • f (past t x u, z))
      (before t x)) := by
    refine Ev.forall_imp.mpr fun u hu => ?_
    have hy : Here l t (past t x u) := (h.bay hx hu).here
    have hp := OK.compose ((Drift.const x).prodMk Drift.id) (h.past_ok hx hu)
    have ha := (OK.compose hp.drift (h.lapse_ok hy)).smulL
      (OK.compose (hp.drift.prodMk (.const z)) (hf _ hy))
    exact ha.diff.mono fun h => h.continuousAt.continuousWithinAt
  evt [h.site hx, hs, (h.forward hf (x, z) hx).diff, hc, hg] with h hs hd hc hg
  exact h.forward_eq f z hs hd hc hg

/-- True transport solution before trimming region. Germ by interior
equation at points away from hem; darkness at hem (thus no need to
differentiate Duhamel formula at launch). -/
lemma ring_eq (hf : AirOK l K t f (fun _ => w)) (hr : Ev (l.Rest t f))
    (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) (he : Ev (now z.1 < t.hi 0 - 1)) :
    Ev (l.carry t (l.ringOut t f) =ᶠ[𝓝 z] f) := by
  have heq : Ev (∀ y ∈ t.image, launch t < now y →
      ∀ a, l.carry t (l.forward t f) (y, a) = f (y, a)) :=
    Ev.forall_imp.mpr fun _ hy => Ev.imp_iff.mpr fun hs =>
      Ev.forall_iff.mpr fun a => h.forward_eq hf ⟨hx.tile, hy⟩ a hs
  evt [hr, hx.tile, hx.image, h.tile hx.tile, h.std, he, heq] with hr ht hx h a he heq
  by_cases hm : l.hem t z.1
  · have hb := (h.hem' hx a.toBoard hm).resolve_right (by linarith)
    have hf := hr.dark _ hx hb
    have hv := (hr.ring a.toBoard h).dark _ hx hb
    have hu : l.ringOut t f =ᶠ[𝓝 z] 0 := by
      filter_upwards [continuousAt_fst.eventually hv] with y hy
      exact hy _
    filter_upwards [continuousAt_fst.eventually hf, hu.eventually_nhds] with y hy hv
    rw [carry_zero hv, hy]
  · have hs := lt_of_le_of_ne (h.times hx).1 (fun hh => hm (.inl hh.symm))
    filter_upwards [continuousAt_fst.eventually (a.inside ht hx hm),
      continuousAt_fst.eventually ((continuous_apply _).continuousAt.eventually (lt_mem_nhds hs)),
      (ring_forward (l := l) (f := f) he).eventually_nhds] with y hy hs hf
    rw [carry_congr hf]
    exact heq _ hy hs _

lemma carry_ok (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) (hf : OK K f z w) :
    OK K (l.carry t f) z w := by
  have hc := OK.pullL (z := z) (h.cov_ok hx)
  have hw := (h.raw (h.on hx)).weight (h.lab hx 0).angle
    (h.adm (h.on hx)) (h.near_time hx)
  refine OK.add ((OK.fixed _).smulL (OK.sum fun i =>
    (hc.app i).smulL (hf.pd (xword i)))) ?_
  exact ((OK.pullL (hw.clm action)).eval hf).mono (by dominance)

lemma terminal (hx : Here l t x) (he : Ev (t.hi 0 - 1 ≤ now x)) :
    K.Negl (wt t x) := by
  intro b
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  have hc : K.g.Dom (wt t x) (K.val ^ (-(n:ℝ))) := by
    have hq : Ev (‖wt t x‖ ≤ Real.exp (1/2) * (K.val ^ (-(n:ℝ)))) := by
      evt [h.ready n, hx.tile, he] with h ht he
      rw [Real.rpow_neg K.pos.le, Real.rpow_natCast, Real.norm_of_nonneg (wt_pos ..).le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.endWeight _ ht) (Real.exp_pos _).le)
      rw [wt, ← Real.exp_add, Real.exp_le_exp]
      unfold now at he
      linarith
    dominance only [hq]
  dominance only [hc, hn]

lemma ring_residual (hr : Ev (l.Rest t f))
    (hf : AirOK l K t f (fun _ => w))
    (hw : AirOK l K t f (fun x => small K * wt t x)) (b : ℝ) :
    AirOK l K t (l.carry t (l.ringOut t f) - f) (fun _ => K.val ^ b) := by
  intro z hx
  by_cases he : Ev (now z.1 < t.hi 0 - 1)
  · refine OK.zero.congr ?_
    evt [h.ring_eq hf hr z hx he] with he
    filter_upwards [he] with y hy; rw [Pi.sub_apply, hy, sub_self]
  · rw [← Ev.not_iff] at he; push Not at he
    refine ((h.carry_ok z hx (h.ring_weight hw z hx)).sub (hw z hx)).mono ?_
    unfold small; dominance only [h.terminal hx he]

end Rich

/-! ## Mean and circle primitive -/

open Cyc (mean prim)

-- Our Loops property is Cyc.Per. Use the cyclic primitive after
-- subtracting the value at angle zero to simplify weighted estimates.

def high (f : Field.Air) (z : X 4 × ℝ) := f z - f (z.1, 0)

lemma high_loops {f : Field.Air} (h : Loops f) : Loops (high f) :=
  fun x z => congrArg (· - f (x, 0)) (h x z)

/-- Negative of an angular primitive of the mean-free part. -/
def undo (f : Field.Air) (z : X 4 × ℝ) := -prim (high f) z

lemma undo_loops {f : Field.Air} (h : Loops f) : Loops (undo f) :=
  fun x z => congrArg Neg.neg (Cyc.Per.prim (high_loops h) x z)

lemma undo_dark {f : Field.Air} {x : X 4}
    (h : ∀ᶠ y in 𝓝 x, ∀ u, f (y, u) = f (y, 0)) : Dark (undo f) x := by
  filter_upwards [h] with y hy z
  rw [undo, prim, silence, neg_zero]
  intro u _
  simp [high, hy (z+u)]

lemma undo_deriv {f : Field.Air} (hp : Loops f) (x : X 4) (z : ℝ)
    (hf : Continuous (fun u => f (x, u))) :
    HasDerivAt (fun u => undo f (x, u)) (mean f x - f (x, z)) z := by
  have hc : Continuous (fun u => high f (x, u)) := hf.sub (continuous_const (y := f (x, 0)))
  refine (Cyc.prim_deriv hc (high_loops hp x) z).neg.congr_deriv ?_
  have hm : mean (high f) x = mean f x - f (x, 0) :=
    (Cyc.mean_sub (g := fun z => f (z.1, 0)) hf (continuous_const (y := f (x, 0)))).trans
      (congrArg _ (Cyc.mean_base (fun y => f (y, 0)) x))
  rw [Cyc.osc, hm, high, sub_sub_sub_cancel_right, neg_sub]

lemma mean_here {f : Field.Air} {x : X 4} {v : Ten ℝ} (h : ∀ z, f (x, z) = v) :
    mean f x = v :=
  (Cyc.mean_congr (g := fun _ => v) h).trans (Cyc.mean_base (fun _ => v) x)

lemma OK.undo {f : ℋ Field.Air} {w : ℋ ℝ} (z : ℋ (X 4 × ℝ)) (g : ℋ TenF)
    (h : ∀ u : ℋ ℝ, OK K (fun y => f y - g y.1) (z.1, u) w) :
    OK K (undo f) z w := by
  have hi (u : ℋ ℝ) : OK K (high f) (z.1, u) w := by
    simpa [high, sub_sub_sub_cancel_right] using!
      (h u).sub (OK.compose (Drift.id.fst.prodMk (.const 0)) (h 0))
  exact (Cyc.sym_prim hi z.2).neg

lemma θderiv {f : Field.Air} {x : X 4} {z : ℝ} (h : DifferentiableAt ℝ f (x, z)) :
    HasDerivAt (fun u => f (x, u)) (pd θword f (x, z)) z :=
  h.along_right

/-! ## A full iteration -/

namespace Loom

def pluck (l : Loom) (k : ℝ) (s c : Cloth) := undo (l.error k s c)
def hum (l : Loom) (k : ℝ) (s c : Cloth) := mean (l.error k s c)
def stepV (l : Loom) (k : ℝ) (s c : Cloth) (t : Tube) :=
  l.ringOut t (l.pluck k s c)

def mid (c : Cloth) (b : TenF) : Cloth := { c with b := c.b + b }
def tone (l : Loom) (s c : Cloth) (b : TenF) (t : Tube) :=
  l.glide t (-l.split s (mid c b) t)
def nextCloth (l : Loom) (k : ℝ) (s c : Cloth) (b : TenF) : Cloth :=
  { mid c b with
    φ := fun t => c.φ t + l.tone s c b t
    V := fun t => c.V t + l.stepV k s c t }

variable {l : Loom} {s c : Cloth} {k : ℝ}

structure Thread (l : Loom) (s c : Cloth) : Prop where
  std : l.Standard
  neat : l.Neat c
  seed : l.Neat s
  fixed : l.Fixed c s

lemma Neat.dark_song (a : l.Board) (h : l.Neat c) {t : Tube} {x : X 4}
    (ht : t ∈ l.tiles) (hx : x ∈ t.image) (hm : l.hem t x) :
    ∀ᶠ y in 𝓝 x, ∀ z, l.song k c (y, z) = l.law.F c.b y := by
  filter_upwards [h.song_tile (k := k) a ht hx, (h.dark _ ht _ hx hm).eventually_nhds]
    with y he hd z
  rw [he]
  exact Dark.strike hd z ..

namespace Thread

variable (h : l.Thread s c)
include h

lemma rest {t} (ht : t ∈ l.tiles) : l.Rest t (l.pluck k s c) := by
  refine ⟨undo_loops (error_loops h.neat h.seed), fun x hx hb => undo_dark ?_⟩
  rcases hb with hm|hr
  · have he : l.hem t x := .inr (.inr hm)
    filter_upwards [h.neat.dark_song (k := k) h.std.toBoard ht hx he,
      h.seed.dark_song (k := k) h.std.toBoard ht hx he] with y hc hs z
    simp only [error, hc, hs]
  · filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hr)] with y hy z
    rw [h.fixed.error h.std hy, h.fixed.error h.std hy]

lemma source : l.Supported (- l.hum k s c) := by
  constructor
  · intro x
    have he := error_periodic (k := k) h.std h.neat h.seed x
    have he' := fun u => congrFun he u
    unfold Function.curry at he'
    simp only [Pi.neg_apply, hum, mean, he']
  intro x hx
  rw [Pi.neg_apply, hum, mean_here (h.fixed.error h.std hx), neg_zero]

lemma mid_thread {b} (hb : l.Supported b) : l.Thread s (mid c b) where
  std := h.std
  seed := h.seed
  neat :=
    ⟨fun x => congrArg₂ (·+·) (h.neat.periodic x) (hb.1 x), h.neat.loops, h.neat.dark⟩
  fixed :=
    ⟨fun x hr => by simp [mid, h.fixed.slow x hr, hb.2 x hr], h.fixed.phase, h.fixed.fast⟩

lemma step_thread {b} (hb : l.Supported b) : l.Thread s (l.nextCloth k s c b) := by
  have hm := h.mid_thread hb
  have hv (t) (ht : t ∈ l.tiles) : l.Rest t (l.stepV k s c t) :=
    (h.rest ht).ring h.std.toBoard (h.std.tile t ht)
  refine ⟨h.std, ⟨hm.neat.periodic, fun t ht x z =>
    congrArg₂ (·+·) (h.neat.loops t ht x z) ((hv t ht).loops x z), ?_⟩, h.seed,
    ⟨hm.fixed.slow, ?_, ?_⟩⟩
  · intro t ht x hx he
    have hu : Dark (l.stepV k s c t) x :=
      (h.rest ht).hem h.std.toBoard (h.std.tile t ht) hx he
    filter_upwards [h.neat.dark t ht x hx he, hu] with y hc hu z
    simp only [nextCloth, Pi.add_apply, hc, hu, add_zero]
  · intro t ht x hx hr
    have hp : l.Halt t (-l.split s (mid c b) t) := by
      intro y hy hw
      simpa using (hm.fixed.split h.std.toBoard ht hy hw).neg
    have eh : l.tone s c b t =ᶠ[𝓝 x] 0 :=
      hp.glide (h.std.tile t ht) h.std.toBoard x hx hr
    simpa using! (h.fixed.phase t ht x hx hr).add eh
  · intro t ht x hx hr
    filter_upwards [h.fixed.fast t ht x hx hr, (hv t ht).dark x hx (.inr hr)]
      with y hc hu z
    simp only [nextCloth, Pi.add_apply, hc, hu, add_zero]

end Thread
end Loom

variable {s c : ℋ Cloth}

namespace Trial

variable {w : ℋ ℝ} (h : Trial l K s c w)
include h

lemma thread : Ev (l.Thread s c) := by
  evt [h.std, h.neat, h.initial.neat, h.fixed] with a c s f
  exact ⟨a, c, s, f⟩

lemma hum (x : ℋ (X 4)) : OK K (l.hum K.val s c) x w :=
  (OK.fixed _).smulL (OK.run (a := 0) (b := fun _ => τ) (f := l.error K.val s c)
    (.fixed _) (fun _ _ => h.error _))

lemma pluck (z : ℋ (X 4 × ℝ)) : OK K (l.pluck K.val s c) z w :=
  OK.undo z (fun _ => 0) (fun _ => by simpa using h.error _)

lemma pluck_weight :
    AirOK l K t (l.pluck K.val s c) (fun x => small K * wt t x) := by
  intro z hx
  let g : ℋ TenF := fun y => l.law.F c.b y - l.band y • l.law.F s.b y
  refine OK.undo z g (fun v => ?_)
  have ht := (h.song_weight (z.1, v) hx).sub
    ((OK.pullL (z := (z.1, v)) (h.band (h.on hx))).smulL (h.initial.song_weight (z.1, v) hx))
  refine ht.congr ?_
  evt []; filter_upwards with y
  simp only [Loom.error, g, smul_sub]; abel

lemma fastOK (t : ℋ Tube) :
    AirOK l K t (l.stepV K.val s c t) (fun _ => w) :=
  h.ring fun z _ => h.pluck z

lemma fastWeight (t : ℋ Tube) :
    AirOK l K t (l.stepV K.val s c t) (fun x => small K * wt t x) :=
  h.ring_weight h.pluck_weight

lemma voice (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) (n : ℝ) :
    OK K (fun y =>
      l.carry t (pd θword (l.stepV K.val s c t)) y -
        (l.hum K.val s c y.1 - l.error K.val s c y)) z (K.val ^ n) := by
  have hr : Ev (l.Rest t (l.pluck K.val s c)) := by
    evt [h.thread, hx.tile] with h ht; exact h.rest ht
  have he : OK K (l.carry t (l.stepV K.val s c t) - l.pluck K.val s c) z (K.val ^ n) :=
    h.ring_residual hr (fun y _ => h.pluck y) h.pluck_weight n z hx
  have hc : Ev (Continuous (l.error K.val s c)) := by
    simp only [continuous_iff_continuousAt]
    exact Ev.forall_iff.mpr fun y => (h.error y).diff.mono (·.continuousAt)
  refine (he.pd θword).congr ?_
  evt [he.cat 1, (h.fastOK t z hx).cat 2, h.thread, hc]
    with he hv h hc
  filter_upwards [he.eventually (by decide), hv.eventually (by decide)] with y he hv
  have hd := θderiv (x := y.1) (z := y.2) (he.differentiableAt (by decide))
  have ht := undo_deriv (error_loops h.neat h.seed) y.1 y.2
    (hc.comp (continuous_const.prodMk continuous_id'))
  change HasDerivAt (fun u => l.pluck K.val s c (y.1, u))
    (l.hum K.val s c y.1 - l.error K.val s c y) y.2 at ht
  have hh := (hd.add ht).deriv
  simp only [Pi.add_def, Pi.sub_apply, sub_add_cancel] at hh
  rw [l.carry_θ _ hv] at hh
  exact sub_eq_iff_eq_add.mpr hh

end Trial

/-- Entry ticket to the iteration step. Current accuracy `w` already
small but non-negligible; slow correction `b` chosen by linear solve. -/
structure Pass (l : ℋ Loom) (K : Scale) (s c : ℋ Cloth) (w : ℋ ℝ) (b : ℋ TenF) : Prop
    extends Trial l K s c w where
  dom : K.g.Dom w (small K)
  lo : ∃ n : ℝ, K.g.Dom (K.val ^ n) (small K * w)
  supp : Ev (l.Supported b)
  eqn : Ev (EqOn (l.law.linF l.g b) (-l.hum K.val s c) l.ball)
  perturb : AllOn l K b w

namespace Pass

variable {b : ℋ TenF} {w : ℋ ℝ} (h : Pass l K s c w b)
include h

lemma mid : Bundle l K (mid c b) where
  toRich := h.toRich
  neat := by
    evt [h.thread, h.supp] with h hb; exact (h.mid_thread hb).neat
  slow x hx := by
    simpa [Loom.mid, Pi.sub_def, Pi.add_def, add_sub_right_comm] using!
      (h.slow x hx).add ((h.perturb x hx).mono h.dom)
  phase := h.phase
  weighted := h.weighted

lemma mid_split (hx : Here l t x) :
    OK K (l.split s (Loom.mid c b) t) x w := by
  have ch := h.mid.stem_sub h.toBundle hx (w := w)
    (by simpa [Loom.mid] using h.perturb x (h.on hx))
    (by simp only [Loom.mid, sub_self]; exact OK.zero)
  simpa [split] using! ch.add (h.split hx)

lemma tone_ok (hx : Here l t x) : OK K (l.tone s c b t) x w :=
  h.glide (fun hy => (h.mid_split hy).neg) hx

local notation "Cnew" => (l.nextCloth K.val s c b)
local notation "Cmid" => (Loom.mid c b)

lemma stepped : Ev (l.Thread s Cnew) := by
  evt [h.thread, h.supp] with h hb; exact h.step_thread hb

lemma bundle : Bundle l K Cnew where
  toRich := h.toRich
  neat := h.stepped.mono (·.neat)
  slow := h.mid.slow
  phase hx := by
    simpa [nextCloth, Pi.sub_def, Pi.add_def, add_sub_right_comm] using!
      (h.phase hx).add ((h.tone_ok hx).mono h.dom)
  weighted {t z} hx := (h.weighted hx).add (h.fastWeight t z hx)

lemma split_gain (hx : Here l t x) : OK K (l.split s Cnew t) x (small K * w) := by
  have hv : OK K ((Cnew).φ t - (Cmid).φ t) x w := by
    simpa [nextCloth, Loom.mid] using h.tone_ok hx
  have hu := h.bundle.stem_rem h.mid hx (Ev.all rfl) hv
  have he : Ev (l.light t (l.tone s c b t) =ᶠ[𝓝 x] -l.split s Cmid t) :=
    h.glide_eq (fun hy => (h.mid_split hy).neg) hx
  refine hu.congr ?_
  evt [he]
  filter_upwards [he] with y he
  have eq : (Cnew).φ t - (Cmid).φ t = l.tone s c b t := by simp [nextCloth, Loom.mid]
  rw [Pi.sub_apply, eq, he]
  simp only [split, Pi.neg_apply, Pi.sub_apply]
  ring

lemma bdiff : AllOn l K ((Cnew).b - c.b) w := by
  simpa [nextCloth, Loom.mid] using h.perturb

lemma linear (hx : Inside l x) :
    Ev (l.law.linF l.g ((Cnew).b-c.b) =ᶠ[𝓝 x] -l.hum K.val s c) := by
  evt [h.eqn, hx.germ] with he hg
  simpa [nextCloth, Loom.mid] using! (hg.mono (fun _ hy => he hy) :
    l.law.linF l.g b =ᶠ[𝓝 x] -l.hum K.val s c)

lemma tile_err (z : ℋ (X 4 × ℝ)) (hx : Here l t z.1) :
    OK K (l.error K.val s Cnew) z (small K * w) := by
  obtain ⟨n, hn⟩ := h.lo
  have hv : OK K ((Cnew).V t - c.V t) z w := by
    simpa [nextCloth] using h.fastOK t z hx
  have hp : OK K ((Cnew).φ t - c.φ t) z.1 w := by
    simpa [nextCloth] using h.tone_ok hx
  have hu := h.bundle.song_rem h.toBundle z hx h.bdiff hp hv
  refine (hu.add ((h.voice z hx n).mono hn)).congr ?_
  evt [h.linear (h.inside hx)] with he
  filter_upwards [continuousAt_fst.eventually he] with y he
  have eq : (Cnew).V t - c.V t = l.stepV K.val s c t := by simp [nextCloth]
  rw [he, eq, Pi.neg_apply]
  unfold error
  abel

lemma error (z : ℋ (X 4 × ℝ)) (hx : Inside l z.1) :
    OK K (l.error K.val s Cnew) z (small K * w) := by
  rcases lit_case l z.1 with hd|⟨t, m, ht⟩
  · have hu := h.bundle.force_rem h.toBundle h.bdiff hx
    refine (OK.pullL (z := z) hu).congr ?_
    evt [hd, h.std, h.linear hx] with hd hs he
    filter_upwards [continuousAt_fst.eventually (hs.near_dark hd), continuousAt_fst.eventually he]
      with y hd he
    have hm : l.hum K.val s c y.1 =
        l.law.F c.b y.1 - l.band y.1 • l.law.F s.b y.1 := by
      apply mean_here
      intro u
      rw [Loom.error, song_default hd, song_default hd]
    rw [Pi.sub_apply, he, Pi.neg_apply, hm, Pi.sub_apply]
    rcases y with ⟨x, u⟩
    rw [Loom.error, song_default hd, song_default hd]
    abel
  · refine OK.of_echo ?_ m (h.tile_err _ ht)
    evt [h.stepped] with hs
    exact error_periodic hs.std hs.neat hs.seed

lemma trial : Trial l K s Cnew (small K * w) :=
  ⟨h.bundle, h.initial, h.stepped.mono (·.fixed), h.split_gain, h.error⟩

end Pass

lemma Trial.improve {w : ℋ ℝ} (h : Trial l K s c w) (hd : K.g.Dom w (small K))
    (hl : ∃ n : ℝ, K.g.Dom (K.val ^ n) (small K * w)) :
    ∃ d : ℋ Cloth, Trial l K s d (small K * w) := by
  obtain ⟨b, he, hb⟩ := h.solve (f := -l.hum K.val s c) (h.thread.mono (·.source))
    (fun x => (h.hum x).neg)
  have hp : Pass l K s c w b :=
    ⟨h, hd, hl, he.mono (·.1), he.mono (·.2), fun x _ => hb x⟩
  exact ⟨_, hp.trial⟩

theorem Start.iterate (h : Start l K s) (p : ℝ) :
    ∃ c : ℋ Cloth, Trial l K s c (K.val ^ p) := by
  have hi (n : ℕ) : ∃ c : ℋ Cloth, Trial l K s c (K.val ^ (-0.25 - n/4 : ℝ)) := by
    induction n with
    | zero => exact ⟨s, by simpa [small] using h.trial⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have he [Cur] : K.val ^ (-0.25 - (n+1:ℕ)/4 : ℝ) =
          small K * K.val ^ (-0.25 - n/4 : ℝ) := by
        unfold small
        rw [← Real.rpow_add K.pos]
        push_cast
        ring_nf
      simp only [he]
      refine hc.improve ?_ ⟨_, Gauge.Dom.congr Gauge.Dom.refl (Ev.all he.symm)⟩
      unfold small; dominance
  obtain ⟨n, hn⟩ := exists_nat_gt (-4*p)
  obtain ⟨c, hc⟩ := hi n
  have hd : K.g.Dom (K.val ^ (-0.25 - n/4 : ℝ)) (K.val ^ p) := by dominance only [hn]
  exact ⟨c, hc.toBundle, h, hc.fixed, fun hx => (hc.split hx).mono hd,
    fun z _ => (hc.error z).mono hd⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Weaving
