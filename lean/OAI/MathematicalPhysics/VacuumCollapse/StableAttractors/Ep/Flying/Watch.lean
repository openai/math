module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeFlights
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSoundingsDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooring
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing

/-!
# Calibration and variational preliminaries

Compare actual and nominal launch throughout the rail (even infinitely
deep) with first derivatives. Move to the cue point, differentiate
the exact axis tracing and nominal chart tracing. Gives the calibration
test with power-small errors (`Fleck`); if `Sharp`, also at shutter
precision. Also keep the derivative identities and estimates needed
for Jacobi tests fanning out from the waist.

* `Watch`: working epoch assumptions.
* `Book`: data and hypotheses for a particular build.
* `Post`: axis query (`u` tube label, `T` stamp on the schedule).
* `Moment`: nominal cylinder-chart query corresponding to T;
  `Sight` combines with `Post`.
* `Neighbor`: nearby warm point, typically by varying only the
  transverse tube coordinates.
* `Book.calibrated`: for the `Calibration` contract.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

set_option autoImplicit false
open scoped Accelerate
open Set Function Filter Topology

open StableAttractors.Extensions
open scoped Dominance Price
open Ribbon Ribbon.Launch Gauge Wedge Cyl Rail ER

-- Uniform use of the watch/epoch assumptions throughout the calibration argument.

set_option linter.unusedSectionVars false
attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder

/-! ## Gaze: the master event, as a function of launch parameters

Master event as seen by a launch `L`, queried in stamp/key space. In the
tail it factors through an event in the tail chart (`eye`). Reading
actual against nominal, the event changes by mist-order through one
derivative. Crucially this is true even in the deep zone. -/

section Stability
variable [Epoch] [Wheel] {n : ℕ} {D : Reed n} {A : ℋ Rail}

/-- Looking out of master at some stamp and starting launch label. -/
structure Gaze (A : ℋ Rail) (z : ℋ Z) : Prop extends Pilot A where
  reach : Rail.Reach A z.1
  key : Fleck z.2 A.key

def eventL : Z →L[ℝ] X 4 := (ContinuousLinearMap.fst ℝ _ _).comp foldL

abbrev see (L : Launch) := uncurry L.E
abbrev eye (L : Launch) (z : Z) := Ray.event z.1 (L.Z z.1 z.2)

variable {z z' : ℋ Z} {L : ℋ Launch}

namespace Gaze

lemma eye_drift (u : DeepLow L z.1 z.2) :
    ordinary.Drift 2 (eye L) z 1 1 :=
  ((Drift.id.clm (ContinuousLinearMap.fst ℝ ℝ (Ray.Phase 3))).prodMk u.z.drift).clm eventL

lemma see_eye (u : DeepLow L z.1 z.2) :
    Ev (see L =ᶠ[𝓝 z] fun y => L.C (eye L y)) :=
  u.deep.mono fun i => i.eventually.mono fun _ j => congrArg Prod.fst j.push

variable (h : Gaze A z)
include h

lemma near (f : Fleck z' z) : Gaze A z' :=
  ⟨h.toPilot, reach_more h.reach f.fst, f.snd.trans h.key⟩

section

variable (e : Ev (z.1 ≤ A.mast + 2))
include e

lemma ref_deep : DeepRef K A.nominal z.1 A.key :=
  Track.deepRef h.toPilot h.reach e

lemma ref_low : DeepLow A.nominal z.1 z.2 := ((h.ref_deep e).recenter h.key).low

lemma dive : Dive A z.1 (eye A.nominal z) :=
  Track.phase_dive h.toPilot h.reach e ((h.ref_deep e).halo h.key)

variable (q : D.Eligible A)
include q

lemma early : Early D A z.1 := ⟨q, h.reach, e⟩

lemma act_low : DeepLow (Act D A) z.1 z.2 := (h.early e q).low h.key

lemma flight : Flight D A z.1 (eye (Act D A) z) :=
  (h.early e q).phase ((h.early e q).halo h.key)

lemma eye_diff : K.g.Sym 1 (fun y => eye (Act D A) y - eye A.nominal y) z 1 mist := by
  have m := ((h.early e q).deep.recenter h.key).compare
  refine ((Sym.zero.prodMk m).clm eventL).congr ?_
  refine .all (Eventually.of_forall fun y => ?_)
  simpa only [Prod.mk_sub_mk, sub_self] using!
    (map_sub eventL (y.1, (Act D A).Z y.1 y.2) (y.1, A.nominal.Z y.1 y.2)).symm

lemma early_diff : K.g.Sym 1 (fun y => see (Act D A) y - see A.nominal y) z 1 mist := by
  let a := h.act_low e q
  let r := h.ref_low e
  have d := h.eye_diff e q
  have m : K.g.Sym 1 (fun y => (Act D A).C y - A.nominal.C y)
      (eye (Act D A) z) 1 mist := by
    simpa using! ((h.flight e q).ship_stitch.low.lower (by decide : (1 : ℕ∞) ≤ 300))
  have da := (eye_drift a).of_ordinary.lower (P := K.g) (by decide : (1 : ℕ∞) ≤ 2)
  refine ((pass da m).add (d.comp_sub_one (g := A.nominal.C) da
    ((eye_drift r).of_ordinary.lower (by decide : (1 : ℕ∞) ≤ 2)) ?_)).congr ?_
  · intro x m
    have f := (h.dive e).near ((fleck_mist d.val).symm.seg m)
    exact ((f.map_sym f.short).lower ((by decide : (1 : ℕ∞) + 1 ≤ 4).trans lev4)).drift
  · evt [see_eye a, see_eye r] with i j
    filter_upwards [i, j] with y i j
    rw [i, j]
    exact (sub_add_sub_cancel ..).symm
end

lemma arc_low (e : Ev (A.mast ≤ z.1)) : ArcLow A.nominal z.1 z.2 :=
  ((Track.arcRef h.toPilot h.reach e).recenter h.key).low

lemma arc (q : D.Eligible A) (e : Ev (A.mast ≤ z.1)) :
    NearArc K A.nominal z.1 z.2 (Act D A) mist :=
  letI : Steering := (inferInstance : Wheel)
  (q.arc h.reach e).recenter h.key

lemma split : Ev (z.1 ≤ A.mast + 2) ∨ Ev (A.mast ≤ z.1) := by
  by_cases e : Ev (A.mast ≤ z.1)
  · exact .inr e
  left; evt [Ev.not_iff.mpr e]; linarith

/-- Free master derivatives throughout. -/
def Stable (L : ℋ Launch) (z : ℋ Z) :=
  Ev (L.Runs z.1 z.2) ∧ ordinary.Drift 2 (see L) z 1 1

omit h in
lemma stable_arc (u : ArcLow L z.1 z.2) : Stable L z :=
  ⟨u.runs, u.state.fst.drift⟩

omit h in
lemma stable_early (u : DeepLow L z.1 z.2)
    (p : ordinary.Drift 2 L.C (eye L z) 1 1) : Stable L z :=
  ⟨u.deep.mono Deep.runs, (passing (eye_drift u) p).congr (see_eye u)⟩

lemma base : Stable A.nominal z := by
  rcases h.split with e | e
  · exact stable_early (h.ref_low e) ((h.dive e).map_drift.lower
      ((by decide : (2 : ℕ∞) ≤ 4).trans lev4))
  · exact stable_arc (h.arc_low e)

lemma act (q : D.Eligible A) : Stable (Act D A) z := by
  rcases h.split with e | e
  · exact stable_early (h.act_low e q) ((h.flight e q).map_gear.1.lower (by decide))
  · exact stable_arc (h.arc q e).low

lemma diff (q : D.Eligible A) :
    K.g.Sym 1 (fun y => see (Act D A) y - see A.nominal y) z 1 mist := by
  rcases h.split with e | e
  · exact h.early_diff e q
  · exact (h.arc q e).compare.fst
end Gaze
end Stability

/-! ## Accounting for the case with optional shutter-level precision -/

section
variable {E F G ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x y z : ℋ E} {v w : ℋ F} {f : ℋ (E → F)}

section
variable [Axes E ι] [Fintype ι] {P : Gauge} {s : ℋ ℝ} {k : ℕ∞}

lemma fdDom (h : P.Drift k f x 1 s) (hm : 1 ≤ k := by decide) :
    P.Dom (fderiv ℝ f x) s :=
  h.d1_one hm
end

variable [Epoch]

/-- Fleck at least; also shutter precision if p. -/
structure Match (p : Prop) (x y : ℋ E) : Prop where
  near : Fleck x y
  key : p → K.g.Dom (x - y) shutter

namespace Match
variable {p : Prop}

lemma paid (h : K.g.Dom (x - y) shutter) : Match p x y :=
  ⟨by unfold Fleck; dominance only [Fleck.zero_iff.mp Tariff.narrow, h], fun _ => h⟩

lemma of_eq (e : Ev (x = y)) : Match p x y :=
  paid (Dom.zero.congr (by evt [e] with e; simp [e]))

lemma symm (h : Match p x y) : Match p y x :=
  ⟨h.near.symm, fun i => by simpa using (h.key i).neg⟩

lemma trans (h : Match p x y) (g : Match p y z) : Match p x z :=
  ⟨h.near.trans g.near, fun i => by simpa using (h.key i).add (g.key i)⟩

lemma bounded (h : Match p x y) (hy : ordinary.Dom y 1) : ordinary.Dom x 1 :=
  h.near.bounded hy

lemma mono (h : Match p x y) (m : K.g.Dom (v - w) ‖x - y‖) : Match p v w :=
  ⟨fun i => h.near (i.trans m.norm), fun i => m.trans (h.key i).norm⟩

lemma pair (h : Match p x y) (g : Match p v w) : Match p (x, v) (y, w) :=
  ⟨h.near.pair g.near, fun i => (h.key i).prodMk (g.key i)⟩

lemma along (x : ℋ E) {P : Gauge} : P.Dom x ‖x‖ := .of_le (.all (by simp))

lemma clm (h : Match p x y) (L : E →L[ℝ] F) : Match p (L x) (L y) :=
  h.mono (by simpa using (along (x - y)).clm L)

lemma right (h : Match p x y) (b : ordinary.Dom w 1)
    (B : E →L[ℝ] F →L[ℝ] G) :
    Match p (B x w) (B y w) :=
  h.mono (by simpa using (along (x - y)).bilinear b.of_ordinary B)

lemma bi (h : Match p x y) (g : Match p v w) (a : ordinary.Dom y 1) (b : ordinary.Dom w 1)
    (B : E →L[ℝ] F →L[ℝ] G) : Match p (B x v) (B y w) :=
  (h.right (g.bounded b) B).trans (g.right a B.flip)

lemma act {a b : ℋ (E →L[ℝ] F)} (h : Match p a b) (hx : ordinary.Dom x 1) :
    Match p (a x) (b x) := h.right hx (ContinuousLinearMap.id ℝ _)

lemma move [Axes E ι] [Fintype ι] (h : Match p x y)
    (hf : ∀ z : ℋ E, Fleck z y → ordinary.Drift 1 f z 1 1) :
    Match p (f x) (f y) :=
  h.mono (dom_seg fun _ m => (hf _ (h.near.symm.seg m)).of_ordinary)
end Match
end

section
variable [Epoch]

/-- Positive and bounded below. -/
def Fast (u : ℋ ℝ) :=
  Ev (0 < u) ∧ ordinary.Dom (1 : ℋ ℝ) u

lemma Fast.mul {u v : ℋ ℝ} (hu : Fast u) (hv : Fast v) : Fast (u * v) :=
  ⟨by evt [hu.1, hv.1] with a b; exact mul_pos a b, by simpa using hu.2.mul hv.2⟩

lemma Fast.near {u v : ℋ ℝ} (hu : Fast u) (g : Fleck v u) : Fast v := by
  have a : Ev (‖v - u‖ < u / 2) := by
    dominance only [cv_zero_iff.mp g.cv, hu.1, hu.2]
  have a : Ev (0 < v ∧ u < v * 2) := by
    evt [a] with a; rw [Real.norm_eq_abs, abs_lt] at a
    constructor <;> linarith
  exact ⟨a.mono And.left, by dominance only [a.mono And.right, hu.1, hu.2]⟩

/-- Velocity calibration at the given precision. -/
structure Flash (p : Prop) (a V : ℋ (X 4)) : Prop where
  bd : ordinary.Dom a 1
  fast : Fast (a 0)
  aim : Match p a (a 0 • V)

variable {p : Prop} {a b V : ℋ (X 4)}

lemma Flash.bound (h : Flash p a V) : ordinary.Dom V 1 := by
  have b : ordinary.Dom (‖a 0‖ * ‖V‖) 1 := by simpa [norm_smul] using (h.aim.symm.bounded h.bd).norm
  dominance only [b, h.fast.2]

lemma Flash.near (h : Flash p a V) (m : Match p b a) : Flash p b V := by
  have i := m.clm (ContinuousLinearMap.proj 0)
  exact ⟨m.bounded h.bd, h.fast.near i.near,
    m.trans (h.aim.trans (i.symm.right h.bound (ContinuousLinearMap.lsmul ℝ _)))⟩
end

/-! ## Hypotheses and setup for calibrating a build -/

class Watch [Epoch] : Prop where
  wheel : Wheel
  moor : Moored
  walks : Kit.Spacing

attribute [local instance] Watch.wheel

variable [Epoch] [Watch]

structure Book where
  n : ℕ
  D : Reed n
  A : ℋ Rail
  l : ℋ Kit.Lens
  σ : ℋ (X n → Seed)
  builds : D.Builds l A σ
  pass : D.Soundings A σ

namespace Book
variable (b : Book)

abbrev tube : ℋ Tube := b.D.draw b.A b.σ b.D.p
abbrev seed : ℋ Seed := b.σ b.D.p
abbrev act : ℋ Launch := Act b.D b.A
abbrev nom : ℋ Launch := b.A.nominal
abbrev span : ℋ Span := b.A.c.s
abbrev sharp := Sharp b.l b.seed

theorem ready : Deck.Ready b.D b.A := b.pass.toReady
theorem ok : Ev b.l.Ok := b.builds.ok
theorem journey : Moor.Journey b.l := Watch.moor.journey b.ok

theorem isRail [Cur] : b.A = rail b.l ∨ b.A = xRail b.l := by
  rcases b.builds.loom with e | e
  · exact .inl (congrFun e.1 _)
  · exact .inr (congrFun e.1 _)

variable [Cur]

theorem invariant {α : Type} (f : Rail → α) (e : f (xRail b.l) = f (rail b.l)) :
    f b.A = f (rail b.l) :=
  b.isRail.elim (congrArg f) (fun h => (congrArg f h).trans e)

theorem nom_eq : b.nom = (rail b.l).nominal :=
  b.invariant Rail.nominal rfl

theorem key_eq : b.A.key = (rail b.l).key :=
  b.invariant Rail.key rfl

theorem span_eq : b.span = (album b.l).s :=
  b.invariant (·.c.s) rfl

theorem line_eq : b.A.line = (rail b.l).line :=
  b.invariant Rail.line rfl

theorem offset_eq : b.A.c.offset = (album b.l).offset :=
  b.invariant (·.c.offset) rfl

end Book

/-! ## Axis differentiation

From the axis of the tube we can map to the master chart directly via
the embedding, or via the cue (stamp/key of the corresponding launch
query). `ribbon` differentiates this triangle; keep track of `finger`
(label derivative of the cue) and `tick` (rate stamp advances).
`scene`, `fd_scene`: in computing the master position and its derivatives,
we may replace the actual master solution by the nominal one, even
at the *unshifted* stamp/key, for a calibration-size error.

At the waist (`T = 0`), `axis_fan` reads off calibration of one velocity,
the u-velocity in master coordinates, from sharpness.
-/

abbrev packL : ℝ × X 2 × ℝ →L[ℝ] X 4 := ixtCLM ℝ

def sheetL : ℝ × ℝ →L[ℝ] X 4 :=
  packL.comp ((ContinuousLinearMap.fst ℝ _ _).prod
    ((0 : ℝ × ℝ →L[ℝ] X 2).prod (ContinuousLinearMap.snd ℝ _ _)))

lemma sheet_u : sheetL (1, 0) = axis _ 0 := by
  ext i; fin_cases i <;> rfl

lemma sheet_t : sheetL (0, 1) = axis _ 3 := by
  ext i; fin_cases i <;> rfl

namespace Book

abbrev cue (b : Book) : ℋ (ℝ × ℝ → Z) :=
  fun z => (b.seed.slide b.span z.1 z.2, b.seed.label z.1)

def Post (b : Book) (u t : ℋ ℝ) :=
  Ep.On b.A (ixt u 0 t)

variable {b : Book} {x : ℋ (X 4)} {u T : ℋ ℝ}

lemma post (h : Ep.On b.A x) : b.Post (x 0) (x 3) := by
  unfold Post Ep.On
  evt [h] with i
  refine ⟨⟨i.1.1, ?_⟩, i.2⟩
  rw [xx_ixt, norm_zero]; exact (norm_nonneg _).trans i.1.2

lemma at_zero (b : Book) : At b.A 0 := by
  unfold At; evt [b.ready.pilot.order]; price

lemma gaze (b : Book) (t : At b.A T) : Gaze b.A (T, b.A.key) :=
  ⟨b.ready.pilot, ⟨_, t, .refl _⟩, .refl _⟩

namespace Post
variable (h : b.Post u T)
include h

lemma time : At b.A T := Ev.mono h fun i => i.2

lemma label : Ev (|u| ≤ 16 * b.span.r) := by
  evt [h] with i
  have f : |u| ≤ 8 * b.span.r := i.1.1
  linarith [abs_nonneg u]

lemma narrow : Ev (|u| ≤ 8 * shutter) := by
  evt [h] with i; rw [← b.ready.r_eq]; exact i.1.1

lemma zero : b.Post u 0 := (Ev.and h b.at_zero).mono fun i =>
  ⟨⟨i.1.1.1, by simpa [xx_ixt] using i.1.1.2⟩, i.2⟩

lemma axes : b.D.Axis b.A b.σ (b.D.draw b.A b.σ) u T :=
  b.pass.drawn.axis h

lemma cue_match : Match b.sharp (b.cue (u, T)) (T, b.A.key) := by
  have a : Match b.sharp (b.seed.slide b.span u T) T :=
    .paid ((b.pass.shift (t := T) h.label).of_ordinary.mono
      (.all (by intro; rw [b.ready.r_eq])))
  exact a.pair ⟨b.pass.loaded.base.key u h.label, fun s => by
    simpa only [key_eq] using s.key u h.narrow⟩

lemma gazed : Gaze b.A (b.cue (u, T)) :=
  (b.gaze h.time).near h.cue_match.near

lemma label_sym : ordinary.Sym 1 b.seed.label u 1 1 :=
  (b.pass.loaded.base.compact u h.label).1.fst

lemma cue_drift : ordinary.Drift 1 b.cue (u, T) 1 1 :=
  h.axes.time.prodMk (passing
    (Drift.id.clm (ContinuousLinearMap.fst ℝ ℝ ℝ)) h.label_sym.drift)

lemma see_act : Gaze.Stable b.act (b.cue (u, T)) :=
  h.gazed.act b.ready.eligible
lemma see_nom : Gaze.Stable b.nom (b.cue (u, T)) :=
  h.gazed.base

lemma drift : ordinary.Drift 1 b.tube.emb (sheetL (u, T)) 1 1 :=
  b.pass.drawn.slope h

lemma germ : Ev (b.tube.emb ∘ sheetL =ᶠ[𝓝 (u, T)] see b.act ∘ b.cue) := by
  evt [h.axes.coords] with c
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually c |>.mono fun _ i => i.2.1

lemma event : Ev (b.tube.emb (ixt u 0 T) = see b.act (b.cue (u, T))) :=
  h.germ.mono EventuallyEq.eq_of_nhds

lemma ribbon : Ev (∀ v,
    fderiv ℝ b.tube.emb (ixt u 0 T) (sheetL v) =
    fderiv ℝ (see b.act) (b.cue (u, T)) (fderiv ℝ b.cue (u, T) v)) := by
  evt [h.germ, h.drift.uc.diff le_rfl, h.see_act.2.uc.diff (by decide),
    h.cue_drift.uc.diff le_rfl] with c d e f
  have m := c.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ d sheetL.differentiableAt, fderiv_comp _ e f, sheetL.fderiv] at m
  exact fun v => DFunLike.congr_fun m v

end Post

abbrev finger (b : Book) (u T : ℋ ℝ) : ℋ Z :=
  fderiv ℝ b.cue (u, T) (1, 0)

abbrev tick (b : Book) (u T : ℋ ℝ) : ℋ ℝ :=
  deriv (b.seed.slide b.span u) T

namespace Post
variable (h : b.Post u T)
include h

lemma finger_key : Ev ((b.finger u T).2 = deriv b.seed.label u) := by
  evt [h.cue_drift.uc.diff le_rfl] with d
  exact d.along_left.snd_val.deriv.symm

lemma tick_eq : Ev (fderiv ℝ b.cue (u, T) (0, 1) = b.tick u T • (1, 0)) := by
  evt [h.cue_drift.uc.diff le_rfl] with d
  have m := d.along_right
  apply Prod.ext
  · simpa [tick] using m.fst_val.deriv.symm
  · simpa using m.snd_val.unique (hasDerivAt_const T (b.seed.label u))
end Post

lemma runDom {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Gauge} {x : ℋ E} {s : ℋ ℝ} {L : ℋ (E →L[ℝ] F)}
    (h : P.Dom L s) (g : P.Dom x 1) : P.Dom (L x) s := by
  simpa using h.bilinear g (ContinuousLinearMap.id ℝ _)

lemma fare : K.g.Dom mist shutter := by
  let : Ladder := Wheel.ladder
  unfold mist shutter dr salt
  exact .of_le (.all (by intro; price +logs only [H.one_lt]))

namespace Post
variable (h : b.Post u T)
include h

lemma finger_bd : ordinary.Dom (b.finger u T) 1 :=
  runDom (fdDom h.cue_drift) (.const _)

lemma tick_vec : ordinary.Dom (b.tick u T • ((1, 0) : Z)) 1 :=
  (runDom (fdDom h.cue_drift) (.const _)).congr h.tick_eq

lemma tick_bd : ordinary.Dom (b.tick u T) 1 := by simpa using h.tick_vec.fst

lemma scene : Match b.sharp (see b.act (b.cue (u, T))) (see b.nom (T, b.A.key)) := by
  have d := h.gazed.diff b.ready.eligible
  exact (Match.paid (d.val.trans fare)).trans
    (h.cue_match.move fun _ f => ((b.gaze h.time).near f).base.2.lower (by decide))

lemma fd_paid : K.g.Dom
    (fderiv ℝ (see b.act) (b.cue (u, T)) - fderiv ℝ (see b.nom) (b.cue (u, T))) shutter := by
  have d := h.gazed.diff b.ready.eligible
  refine ((fdDom d.drift).trans fare).congr ?_
  evt [h.see_act.2.uc.diff (by decide), h.see_nom.2.uc.diff (by decide)] with a m
  exact fderiv_sub a m

lemma fd_scene : Match b.sharp
    (fderiv ℝ (see b.act) (b.cue (u, T))) (fderiv ℝ (see b.nom) (T, b.A.key)) :=
  (Match.paid h.fd_paid).trans (h.cue_match.move fun _ f =>
    (Drift.fderiv_one ((b.gaze h.time).near f).base.2 (by decide)).drift)
end Post

lemma axis_fan (h : b.Post u 0) (s : b.sharp) :
    ∃ θ : ℋ ℝ, Ev (θ ∈ Icc 0 1) ∧
      Flash True (pd 0 b.tube.emb (ixt u 0 0)) (fanVel b.l θ) := by
  let v : ℋ (X 4) :=
    fderiv ℝ (see b.nom) (b.cue (u, 0)) (b.finger u 0)
  let f : ℋ (ℝ → X 4) := fun z => ((rail b.l).orbit nomLoom b.seed z 0).1
  have i : Ev (deriv f u = v) := by
    evt [h.see_nom.2.uc.diff (by decide), h.cue_drift.uc.diff le_rfl] with m d
    have j := m.along_path d.along_left rfl
    have w : f = fun z => see b.nom (b.cue (z, 0)) := by
      unfold cue; rw [nom_eq, span_eq]; rfl
    rw [w]; exact j.deriv
  have vd : ordinary.Dom (deriv f u) 1 :=
    (runDom (fdDom h.see_nom.2) h.finger_bd).congr (i.mono Eq.symm)
  obtain ⟨a, m, θ, ht, d⟩ := s.waist _ h.narrow
  have q : Flash True (deriv f u) (fanVel b.l θ) :=
    ⟨vd, ⟨a, m⟩, Match.paid d⟩
  refine ⟨θ, ht, (q.near (Match.of_eq i).symm).near ?_⟩
  refine (Match.of_eq ?_).trans ((Match.paid h.fd_paid).act h.finger_bd)
  evt [h.ribbon] with r; rw [pd, ← sheet_u]; exact r _

end Book

/-! ## Cylinder chart: reading the nominal ruling

At a `Moment` read the nominal master solution through the cylinder
chart (glass). The resulting map of stamp/key space agrees with ruling
observations `report`, after the appropriate local change of parameters
(`reads`). Its velocity along stamps (`head`) is precisely the chart
ruling velocity up to a bounded factor with positive lower bound.
-/

namespace Book

variable {b : Book} {s : Side} {t T : ℋ ℝ}

lemma placed (b : Book) : ∃ C : ℝ, Ev (b.l.Placed C) := by
  obtain ⟨C, c⟩ := Watch.walks.atlas
  exact ⟨C, (c.and b.ok).mono fun i => i.1.lens i.2⟩

lemma velocity (b : Book) (s : Side) (t : ℋ ℝ) :
    Ev (HasDerivAt (fun z => Ray.event z (b.l.line s z)) (ruleVel b.l s t) t) := by
  obtain ⟨_, c⟩ := StationBounds.wide_regular s
  obtain ⟨_, m⟩ := b.placed
  evt [c, m] with c m
  have y : Ray.Good _ 0 t _ := Ray.good_null.mpr ⟨(c _).1, (m.trace s).ne t⟩
  have d := y.flows.hasDerivAt
  simp only [(m.trace s).flow] at d
  have h := eventL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk d)
  exact h

/-- Chart centered-to-cylinder. -/
abbrev glass (b : Book) (s : Side) : ℋ (X 4 → X 4) :=
  fun x => readCylinder s (x + (album b.l).offset)

abbrev throughGlass (b : Book) (s : Side) : ℋ (Z → X 4) :=
  b.glass s ∘ see b.nom

open Moor (Root)
abbrev seedling (b : Book) := (Moor.start b.l (Moor.factor b.l) : ℋ (Root → Ray.Phase 3))
abbrev knot (b : Book) := (Moor.base b.l : ℋ Root)

lemma knot_key (b : Book) : Ev (b.seedling b.knot = b.A.key) := by
  evt [b.journey.key] with i; rw [key_eq]; exact i

abbrev report (s : Side) : ℋ (Root × ℝ → X 4) :=
  fun z => Ray.event z.2 (through station.wide s z.1.1 z.2 z.1.2)

structure Moment (b : Book) (s : Side) (t T : ℋ ℝ) : Prop where
  time : At b.A T
  chart : Ev (t ∈ b.l.lineTimes s ∧ stamp b.l s t = T)

abbrev center (b : Book) (T : ℋ ℝ) : ℋ (X 4) := see b.nom (T, b.A.key)

lemma sched (b : Book) :
    ∃ C : ℝ, 0 < C ∧ Ev (OnSchedule b.l C) := by
  obtain ⟨C, cp, a⟩ := Watch.moor.schedule
  exact ⟨C, cp, (a.and b.ok).mono fun i => i.1 _ i.2⟩

lemma soften {x y : ℋ (X 4)} {r R a d : ℝ} (h : Ev (rad x ∈ Icc r R))
    (f : Fleck y x) (lo : a < r) (hi : R < d) :
    Ev (rad y ∈ Icc a d) := by
  refine Ev.and ?_ (rad_near (h.mono And.right) f hi)
  by_contra e
  obtain ⟨m, l, u⟩ := exists_between lo
  have k := rad_near ((Ev.not_iff.mpr e).mono fun i => le_of_not_ge i) f.symm l
  exact e ((h.and k).mono fun i => (u.not_ge (i.1.1.trans i.2)).elim)

namespace Moment
variable (m : b.Moment s t T)
include m

lemma window :
    Ev (inCylinder s (b.center T + (album b.l).offset) ∧
        rad (b.center T + (album b.l).offset) ≤ 1.3) := by
  obtain ⟨_, _, c⟩ := b.sched
  evt [m.chart, m.time, c, b.ready.pilot.line T m.time] with i j c a
  have l : (album b.l).s.lo ≤ stamp b.l s t := by rw [i.2, ← span_eq]; exact j.1
  obtain ⟨e, w, _⟩ := c.trace s t i.1 l
  have q : b.center T + (album b.l).offset = b.A.line T := by rw [← offset_eq]; exact a
  rw [q, line_eq, ← i.2]
  exact ⟨w, c.compact _ ⟨l, e⟩⟩

lemma annular (hs : s = .outer) {x : ℋ (X 4)} (h : Fleck x (b.center T)) :
    Ev (rad (x + (album b.l).offset) ∈ Icc 0.4 1.4) := by
  subst s
  have g := h.add (.refl (album b.l).offset)
  have j : Ev (rad (b.center T + (album b.l).offset) ∈ Icc 0.5 1.3) := m.window
  exact soften j g (by norm_num) (by norm_num)

lemma glass {x : ℋ (X 4)} (h : Fleck x (b.center T)) :
    ordinary.Drift 2 (b.glass s) x 1 1 := by
  refine passing (Drift.id.add (.const (album b.l).offset)) ?_
  cases s
  · exact Drift.id
  · exact Fixed.cross_drift _ (by norm_num) (m.annular rfl h)

lemma drift : ordinary.Drift 2 (b.throughGlass s) (T, b.A.key) 1 1 :=
  passing (b.gaze m.time).base.2 (m.glass (.refl _))

lemma reads :
    ∃ C : ℝ, Ev (∃ d, DifferentiableAt ℝ d (b.knot, t) ∧ d (b.knot, t) = T ∧
      deriv (fun v => d (b.knot, v)) t ∈ Ioc 0 C ∧
      (fun z => b.throughGlass s (d z, b.seedling z.1)) =ᶠ[𝓝 (b.knot, t)] report s) := by
  obtain ⟨C, c⟩ := b.journey.reads s t (m.chart.mono And.left)
  refine ⟨C, ?_⟩
  evt [c, m.chart] with i j
  obtain ⟨d, a, e, v, h⟩ := i
  unfold throughGlass
  rw [nom_eq]
  exact ⟨d, a.diff le_rfl, e.trans j.2, v, h.mono fun _ p => p.2⟩

lemma event : Ev (b.glass s (b.center T) = Ray.event t (b.l.line s t)) := by
  obtain ⟨_, c⟩ := m.reads
  evt [c, b.knot_key] with i k
  obtain ⟨_, _, e, _, a⟩ := i
  change b.throughGlass s (T, b.A.key) = _
  rw [← e, ← k]
  exact a.eq_of_nhds

end Moment

abbrev head (b : Book) (s : Side) (T : ℋ ℝ) : ℋ (X 4) :=
  fderiv ℝ (b.throughGlass s) (T, b.A.key) (1, 0)

namespace Moment
variable (m : b.Moment s t T)
include m

lemma heading : Fast (b.head s T 0) ∧ Ev (b.head s T = b.head s T 0 • ruleVel b.l s t) := by
  obtain ⟨C, c⟩ := m.reads
  suffices i : Ev (0 < b.head s T 0 ∧ ‖(1 : ℝ)‖ ≤ C * |b.head s T 0| ∧
      b.head s T = b.head s T 0 • ruleVel b.l s t) from
    ⟨⟨i.mono And.left, C, i.mono fun a => a.2.1⟩, i.mono fun a => a.2.2⟩
  evt [c, b.knot_key, b.velocity s t, m.drift.uc.diff (by decide)] with d k v δ
  obtain ⟨f, df, e, speed, g⟩ := d
  have h : HasDerivAt (fun z => b.throughGlass s (z, b.A.key)) (b.head s T) T := δ.along_left
  -- Differentiate the nominal chart observation along the time parametrization f.
  have q := h.scomp_of_eq t df.along_right.differentiableAt.hasDerivAt e.symm
  have j := g.comp_tendsto
    ((tendsto_const_nhds (x := b.knot)).prodMk_nhds tendsto_id)
  dsimp [comp_def] at j; rw [k] at j
  have a := q.unique (v.congr_of_eventuallyEq j)
  have u := congrFun a 0
  change _ * _ = 1 at u
  have p := pos_of_mul_pos_right (u.symm ▸ zero_lt_one) speed.1.le
  refine ⟨p, ?_, ?_⟩
  · rw [norm_one, abs_of_pos p, ← u]
    exact mul_le_mul_of_nonneg_right speed.2 p.le
  · rw [← a, smul_smul, mul_comm, u, one_smul]

lemma beacon (c : ℋ ℝ) (f : Fast c) (g : ordinary.Dom c 1) :
    Flash b.sharp (c • b.head s T) (ruleVel b.l s t) := by
  have v := runDom (fdDom m.drift) (Dom.const ((1, 0) : Z))
  refine ⟨?_, f.mul m.heading.1, Match.of_eq ?_⟩
  · simpa using g.smul v
  · evt [m.heading.2] with a
    nth_rewrite 1 [a]
    rw [smul_smul]; rfl
end Moment

/-! ## Cylinder chart: reading the embedding

The chart `pane` maps requested stamp/key variations at the cue to actual
cylinder event variations; in it we can read off the variations induced
from the tube axis. It matches the nominal linearization (computed
at the unshifted stamp/key) up to calibration errors. In particular,
calibration of the axis T-velocity is now immediate.
-/

abbrev chart (b : Book) (s : Side) : ℋ (X 4 → X 4) := traceEmb b.l b.tube s

abbrev pane (b : Book) (u T : ℋ ℝ) (s : Side) : ℋ (Z →L[ℝ] X 4) :=
  (fderiv ℝ (b.glass s) (b.tube.emb (ixt u 0 T))).comp
    (fderiv ℝ (see b.act) (b.cue (u, T)))

structure Sight (b : Book) (u T : ℋ ℝ) (s : Side) (t : ℋ ℝ) : Prop
    extends Moment b s t T where
  post : b.Post u T

variable {u : ℋ ℝ}

namespace Sight
variable (p : b.Sight u T s t)
include p

lemma emb_match : Match b.sharp (b.tube.emb (ixt u 0 T)) (b.center T) :=
  (Match.of_eq p.post.event).trans p.post.scene

lemma local_glass : ordinary.Drift 2 (b.glass s) (b.tube.emb (ixt u 0 T)) 1 1 :=
  p.glass p.emb_match.near

lemma pane_match : Match b.sharp (b.pane u T s) (fderiv ℝ (b.throughGlass s) (T, b.A.key)) := by
  have a := p.emb_match.move fun _ h => (Drift.fderiv_one (p.glass h) (by decide)).drift
  have i := p.glass (.refl _)
  have j := (b.gaze p.time).base.2
  refine (a.bi p.post.fd_scene (fdDom i) (fdDom j)
    (ContinuousLinearMap.compL ℝ Z (X 4) (X 4))).trans
    (Match.of_eq ?_)
  evt [i.uc.diff (by decide), j.uc.diff (by decide)] with m n
  change DifferentiableAt ℝ _ (see b.nom (T, b.A.key)) at m
  exact (fderiv_comp _ m n).symm

lemma sheet :
    Ev (∀ v, fderiv ℝ (b.chart s) (ixt u 0 T) (sheetL v) =
      b.pane u T s (fderiv ℝ b.cue (u, T) v)) := by
  evt [p.local_glass.uc.diff (by decide), p.post.drift.uc.diff le_rfl, p.post.ribbon] with i j k
  intro v
  change fderiv ℝ (b.glass s ∘ b.tube.emb) _ _ = _
  rw [fderiv_comp _ i j, ContinuousLinearMap.comp_apply, k]
  rfl

lemma finger :
    Ev (pd 0 (b.chart s) (ixt u 0 T) = b.pane u T s (b.finger u T)) :=
  p.sheet.mono fun i => by rw [pd, ← sheet_u]; exact i _

lemma ticking :
    Ev (pd 3 (b.chart s) (ixt u 0 T) = b.pane u T s (b.tick u T • (1, 0))) := by
  evt [p.sheet, p.post.tick_eq] with i j
  rw [pd, ← sheet_t, i, j]

lemma eye_match : Match b.sharp (b.chart s (ixt u 0 T)) (Ray.event t (b.l.line s t)) :=
  (p.emb_match.move fun _ h => (p.glass h).lower (by decide)).trans (Match.of_eq p.event)

lemma flash : Flash b.sharp (pd 3 (b.chart s) (ixt u 0 T)) (ruleVel b.l s t) := by
  apply (p.beacon _ (show Fast (b.tick u T) from p.post.axes.tick) p.post.tick_bd).near
  refine (Match.of_eq p.ticking).trans ?_
  simpa only [map_smul, head] using p.pane_match.act p.post.tick_vec
end Sight

/-! ## Neighbors: move through the transverse patch
(and, for the waist and crossing tests, through tiny longitudinal
distances too). Use raw Hessian bounds rather than deep-frame bounds.
-/

structure Neighbor (b : Book) (u T : ℋ ℝ) (s : Side) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop
    extends Sight b u T s t where
  here : Ep.On b.A x
  tiny : K.g.Dom (x - ixt u 0 T) (shutter ^ 20)
  warm : ¬ Frost b.A T

lemma shutter_small : Ev (0 < shutter ∧ shutter < 1) :=
  .all (by
    intro; let : Ladder := Wheel.ladder
    unfold shutter dr
    constructor <;> price +logs only [H.one_lt])

lemma aperture : K.g.Dom (shutter ^ 20) shutter := by
  refine .of_le ?_
  evt [shutter_small] with h
  simpa [Real.norm_eq_abs, abs_of_pos h.1] using pow_le_of_le_one h.1.le h.2.le
    (by decide : (20 : ℕ) ≠ 0)
variable {x y z : ℋ (X 4)}
namespace Neighbor
variable (h : b.Neighbor u T s t x)
include h

lemma dist : K.g.Dom (x - ixt u 0 T) shutter :=
  h.tiny.trans aperture

lemma close : Fleck x (ixt u 0 T) :=
  (Match.paid (p := False) h.dist).near

lemma dry : ¬ Frost b.A (x 3) :=
  fun i => h.warm (i.near b.ready.κ_bd (h.close.symm.coord 3).cv.dom)

lemma seg (m : Ev (z ∈ segment ℝ (ixt u 0 T) x)) : b.Neighbor u T s t z := by
  refine ⟨h.toSight, ?_, ?_, h.warm⟩
  · unfold Ep.On; evt [h.post, h.here, m] with i j k
    exact (Span.box_convex ..).segment_subset i j k
  · exact h.tiny.segment_left m

lemma slope : ordinary.Drift 1 b.tube.emb x 1 1 :=
  b.pass.drawn.slope h.here

lemma emb {p : Prop} : Match p (b.tube.emb x) (b.tube.emb (ixt u 0 T)) :=
  .paid ((dom_seg fun _ m => (h.seg m).slope.of_ordinary).trans h.dist.norm)

lemma master : Fleck (b.tube.emb x) (b.center T) :=
  (h.emb.trans h.emb_match).near

lemma raw : K.g.Drift 2 b.tube.emb x (fun _ => shutter⁻¹ ^ 6) 1 := by
  have m := (b.pass.drawn.patch h.here h.dry).fw.low
  refine (m.drift.lower (k := 100) (by decide)).cost ?_
  intro; exact .of_le (.all (by intro; rw [b.ready.r_eq]; simp))

lemma readable : ordinary.Drift 1 (b.chart s) x 1 1 :=
  passing h.slope ((h.glass h.master).lower (by decide))

lemma chart_raw : K.g.Drift 2 (b.chart s) x (fun _ => shutter⁻¹ ^ 6) 1 :=
  passing h.raw (h.glass h.master).of_ordinary

variable {p : Prop}

lemma tiny_fd {f : ℋ (X 4 → X 4)}
    (d : ∀ z, b.Neighbor u T s t z → K.g.Drift 2 f z (fun _ => shutter⁻¹ ^ 6) 1) :
    Match p (fderiv ℝ f x) (fderiv ℝ f (ixt u 0 T)) := by
  have q := drift_segment (fun _ m =>
    ((d _ (h.seg m)).fderiv_iso (l := 1) (by decide)).drift)
    (fun i => Dom.refl.mul (h.tiny.clm (Axes.coord i)))
  refine .paid (q.trans (.of_le ?_))
  evt [shutter_small] with i
  generalize shutter = a at i ⊢
  price +logs only [i.1, i.2]

lemma chart_fd :
    Match p (fderiv ℝ (b.chart s) x) (fderiv ℝ (b.chart s) (ixt u 0 T)) :=
  h.tiny_fd fun _ g => g.chart_raw

lemma pos : Match b.sharp (b.chart s x) (Ray.event t (b.l.line s t)) :=
  (Match.paid ((dom_seg fun _ m => (h.seg m).readable.of_ordinary).trans h.dist.norm)).trans
    h.eye_match

lemma track : Flash b.sharp (pd 3 (b.chart s) x) (ruleVel b.l s t) :=
  h.flash.near (h.chart_fd.act (.const _))

lemma observe (hs : p → b.sharp) : TraceAt b.l b.tube x s t p where
  speed := ⟨h.track.bd, h.track.fast⟩
  near := ⟨h.pos.near, h.track.aim.near⟩
  track i := ⟨h.pos.key (hs i), h.track.aim.key (hs i)⟩

end Neighbor

lemma neighbor (h : Ep.On b.A x)
    (p : b.Sight (x 0) T s t) (w : ¬ Frost b.A T)
    (r : K.g.Dom (x 3 - T) (shutter ^ 20)) :
    b.Neighbor (x 0) T s t x := by
  have d : K.g.Dom (xx x) (shutter ^ 20) := by
    refine .of_le ?_
    evt [b.ready.sep, h, shutter_small] with m i q
    refine i.1.2.trans (m.2.trans ?_)
    rw [b.ready.r_eq]
    generalize shutter = a at q ⊢
    price +logs only [q.1, q.2]
  refine ⟨p, h, ?_, w⟩
  have j : K.g.Dom ((x 0, xx x, x 3) - (x 0, 0, T)) (shutter ^ 20) := by
    simpa [Prod.mk_sub_mk] using (Dom.zero (E := ℝ)).prodMk (d.prodMk r)
  refine (j.clm packL).congr (.all ?_)
  intro; rw [map_sub]; exact congrArg (· - ixt (x 0) 0 T) (ixt_xx x)

lemma neighbor_here (h : Ep.On b.A x)
    (w : ¬ Frost b.A (x 3))
    (c : Ev (t ∈ b.l.lineTimes s ∧ stamp b.l s t = x 3)) :
    b.Neighbor (x 0) (x 3) s t x :=
  neighbor h ⟨⟨(post h).time, c⟩, post h⟩ w (by simp [Dom.zero])

lemma belt (b : Book) : b.Moment .inner b.l.t 0 := by
  refine ⟨b.at_zero, ?_⟩
  obtain ⟨_, _, w⟩ := b.sched
  evt [w, b.journey.pilot.order] with w a
  have i : 0 ≤ (album b.l).hi := a.2.2
  simpa using w.early _ (by linarith : b.l.t ≤ _)

lemma calibrated (b : Book) : Calibrated b.l b.A b.tube b.sharp where
  trace h w _ _ c := (neighbor_here h w c).observe id
  waist {x} h t e := by
    have r : K.g.Dom (x 3 - 0) (shutter ^ 20) :=
      .of_le (by evt [t] with t; simpa using t.trans (le_abs_self _))
    have f := neighbor h ⟨b.belt, (post h).zero⟩ Frost.zero r
    refine ⟨?_, f.observe (fun _ => e)⟩
    obtain ⟨θ, m, a⟩ := axis_fan f.post e
    have j := a.near ((f.tiny_fd (fun _ g => g.raw)).act (.const (axis _ 0)))
    exact ⟨j.fast.1, j.fast.2, θ, m, j.aim.key trivial⟩

end Book

/-! ## Toolkit for the crossing and Jacobi tests

Coverage by moments; comparison of times; variations along the tube
axis (`Live` uses a slightly trimmed region where we have more geometric
information such as a local inverse); inverse bounds on the embedding
and associated charts; chord estimates for comparing the charts
of two nearby tube points.
-/

namespace Book

variable {b : Book} {u T t : ℋ ℝ} {s : Side} {x y : ℋ (X 4)}

lemma label (b : Book) : Labelled b.l := Watch.moor.per b.ok

lemma length (b : Book) :
    Ev (b.A.c.hi ∈ Icc (album b.l).hi (xAlbum b.l).hi) := by
  obtain ⟨c, cp, m⟩ := b.label.longer
  evt [m] with i
  have h : (album b.l).hi ≤ (xAlbum b.l).hi := by linarith
  rcases b.isRail with e | e <;> rw [e]
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

lemma cover (b : Book) (h : At b.A T) :
    ∃ s : Side, ∃ t : ℋ ℝ, b.Moment s t T := by
  have e : ∃ s, Ev (inCylinder s ((rail b.l).line T)) := by
    by_cases g : Ev (rad ((rail b.l).line T) ≤ 1)
    · exact ⟨.inner, g⟩
    · refine ⟨.outer, ?_⟩
      evt [Ev.not_iff.mpr g]
      unfold inCylinder; linarith
  obtain ⟨s, c⟩ := e
  obtain ⟨_, _, d⟩ := b.sched
  have k : Ev (∃ t ∈ b.l.lineTimes s, stamp b.l s t = T) := by
    evt [c, d, h, b.length] with c d i j
    refine d.cover _ ⟨?_, i.2.trans j.2⟩ _ c
    rw [← span_eq]; exact i.1
  obtain ⟨t, m⟩ := Ev.exists_iff.mp k
  exact ⟨s, t, h, m⟩

lemma Moment.outer (m : b.Moment .outer t T) :
    Fast T ∧ ordinary.Dom T 1 := by
  obtain ⟨C, cp, d⟩ := b.sched
  have k : Ev (C⁻¹ ≤ T) := by
    evt [d, m.chart, b.label.terminal] with d i h
    have a := d.increasing .outer b.l.entry t
      ⟨le_rfl, i.1.1.trans i.1.2⟩ i.1 i.1.1
    rw [i.2] at a
    price only [cp, d.entry, h.2, a.1, i.1.1]
  have p : Ev (0 < T) := k.mono fun _ => by price
  exact ⟨⟨p, C, by evt [k]; price⟩, b.ready.pilot.hi.mono_left (by
    evt [m.time, p] with i j; price only [i.2, j])⟩

lemma Moment.inner (m : b.Moment .inner t T) :
    ordinary.Dom (t - b.l.t) T ∧ ordinary.Dom T (t - b.l.t) := by
  obtain ⟨C, cp, d⟩ := b.sched
  have k : Ev (‖t - b.l.t‖ ≤ C * |T| ∧ ‖T‖ ≤ C * |t - b.l.t|) := by
    evt [d, m.chart, b.belt.chart] with d a z
    rcases le_total b.l.t t with h | h
    · have i := d.increasing _ _ _ z.1 a.1 h
      rw [z.2, a.2] at i
      have p := (inv_mul_le_iff₀ cp).mp i.1
      obtain ⟨_, _⟩ := i
      constructor <;> price
    · have i := d.increasing _ _ _ a.1 z.1 h
      rw [z.2, a.2] at i
      have p := (inv_mul_le_iff₀ cp).mp i.1
      obtain ⟨_, _⟩ := i
      constructor <;> price
  exact ⟨⟨C, k.mono And.left⟩, C, k.mono And.right⟩

/-- In bounds for transmitting. -/
abbrev Live (b : Book) (x : ℋ (X 4)) : Prop := InTube b.span b.A.c.hi x

lemma on_live (b : Book) (h : b.Live x) : Ep.On b.A x :=
  b.ready.on_test h

lemma seat (b : Book) (h : b.Live x) : b.Live (ixt (x 0) 0 (x 3)) :=
  ⟨Ev.mono (post (b.on_live h)) fun i => i.1, h.2⟩

lemma Post.live_zero (h : b.Post u T) : b.Live (ixt u 0 0) := by
  have w : Ev (b.span.width < (album b.l).hi) := by
    unfold span
    dominance only [cv_zero_iff.mp b.ready.width.cv, b.label.buffer,
      b.label.terminal.mono And.right]
  refine ⟨Ev.mono h.zero fun i => i.1, 0, ?_⟩
  evt [b.at_zero, b.length, w] with i j k
  exact ⟨i.1, by change 0 ≤ _; simpa using k.le.trans j.1⟩

abbrev reverseD (b : Book) (x : ℋ (X 4)) : ℋ (X 4 →L[ℝ] X 4) :=
  fderiv ℝ b.tube.back (b.tube.emb x)

lemma reverse_bd (b : Book) (h : b.Live x) (v : ordinary.Dom (x 3) 1) :
    ordinary.Dom (b.reverseD x) 1 := by
  have d := b.pass.bounds h |>.2.2.1
  unfold Tube.dj at d
  have e := d.norm
  simp only [norm_smul] at e
  have f : ordinary.Dom (b.tube.jacBack x) 1 := by
    change ordinary.Dom (‖b.A.c.s.d (x 3)‖ * ‖b.tube.jacBack x‖) 1 at e
    have m : ordinary.Dom (1 : ℋ ℝ) (b.A.c.s.d (x 3)) := b.ready.depth_lo v
    dominance only [e, m]
  refine (f.clm Mat.clmEquiv.toContinuousLinearMap).congr ?_
  evt []
  change (jac _ _).clm = _
  rw [jac_eq, Mat.clm_ofCLM]

lemma reverse_deriv (b : Book) (h : b.Live x) :
    Ev (HasFDerivAt b.tube.back (b.reverseD x) (b.tube.emb x)) := by
  evt [(b.pass.geometry.back x h).diff le_top] with d
  have f : DifferentiableAt ℝ b.tube.back (b.tube.emb x) :=
    d.comp (b.tube.emb x) ((differentiableAt_const b.D.p).prodMk differentiableAt_id)
  exact f.hasFDerivAt

lemma reverse (b : Book) (h : b.Live x) :
    Ev (LeftInverse (b.reverseD x) (fderiv ℝ b.tube.emb x)) := by
  evt [b.reverse_deriv h, b.pass.geometry.point x h,
    (b.pass.drawn.slope (b.on_live h)).uc.diff le_rfl] with d p e
  have g : b.tube.back ∘ b.tube.emb =ᶠ[𝓝 x] id :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually p).mono fun _ m => m.back
  have i := g.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_id, fderiv_comp _ d.differentiableAt e] at i
  exact fun v => DFunLike.congr_fun i v

lemma also_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E →L[ℝ] E}
    (h : LeftInverse f g) : RightInverse f g :=
  h.rightInverse_of_surjective ((LinearMap.injective_iff_surjective
    (f := g.toLinearMap)).mp h.injective)

abbrev unchart (b : Book) (s : Side) : ℋ (X 4 → X 4) :=
  fun z => (match s with
    | .inner => z
    | .outer => Cyl.cross .outer z) - (album b.l).offset

abbrev returnD (b : Book) (s : Side) (x : ℋ (X 4)) : ℋ (X 4 →L[ℝ] X 4) :=
  fderiv ℝ (b.tube.back ∘ b.unchart s) (b.chart s x)

namespace Neighbor
variable (h : b.Neighbor u T s t x)
include h

lemma undo : Ev (b.unchart s ∘ b.chart s =ᶠ[𝓝 x] b.tube.emb) := by
  cases s
  · exact .all (Eventually.of_forall fun y => add_sub_cancel_right _ _)
  evt [h.annular rfl h.master, h.slope.uc.continuous] with i j
  have a := (continuous_rad.continuousAt.comp (j.add continuousAt_const)).eventually
    (Ioo_mem_nhds (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.4) i.1)
      (lt_of_le_of_lt i.2 (by norm_num : (1.4 : ℝ) < 1.5)))
  refine a.mono fun y p => ?_
  change Cyl.cross Side.inner.other (Cyl.cross .inner (b.tube.emb y + _)) - _ = _
  rw [cross_cross, add_sub_cancel_right]
  exact p

lemma feedback {z : ℋ (X 4)} (f : Fleck z (b.chart s x)) :
    ordinary.Drift 2 (b.unchart s) z 1 1 := by
  cases s
  · exact Drift.id.sub (.const _)
  have i : Ev (rad (b.chart .outer x) ∈ Icc 0.1 1.1) := by
    evt [h.annular rfl h.master] with i
    change rad (Cyl.cross .inner _) ∈ _
    obtain ⟨a, d⟩ := i
    rw [rad_cross ⟨by price only [a], by price only [d]⟩]
    exact ⟨by price only [d], by price only [a]⟩
  refine (Fixed.cross_drift _ (by norm_num : (0 : ℝ) < 0.05)
    (r := 1.5) ?_).sub (.const _)
  exact soften i f (by norm_num) (by norm_num)

lemma factor (l : b.Live x) :
    Ev (b.returnD s x = (b.reverseD x).comp (fderiv ℝ (b.unchart s) (b.chart s x))) := by
  evt [b.reverse_deriv l, (h.feedback (.refl _)).uc.diff (by decide), h.undo] with d j w
  have k : b.unchart s (b.chart s x) = b.tube.emb x := w.eq_of_nhds
  rw [← k] at d
  exact (d.comp _ j.hasFDerivAt).fderiv
lemma return_left (l : b.Live x) :
    Ev (LeftInverse (b.returnD s x) (fderiv ℝ (b.chart s) x)) := by
  evt [b.reverse l, (h.feedback (.refl _)).uc.diff (by decide), h.readable.uc.diff le_rfl,
    h.undo, h.factor l] with i j k w d
  rw [d]
  intro v
  have m := w.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ j k] at m
  exact (congrArg (b.reverseD x) (DFunLike.congr_fun m v)).trans (i v)

lemma return_bd (l : b.Live x) (v : ordinary.Dom (x 3) 1) :
    ordinary.Dom (b.returnD s x) 1 := by
  have d := (b.reverse_bd l v).bilinear (fdDom (h.feedback (.refl _)))
    (ContinuousLinearMap.compL ℝ (X 4) (X 4) (X 4))
  rw [mul_one] at d
  exact d.congr ((h.factor l).mono Eq.symm)

variable {v S r : ℋ ℝ} (g : b.Neighbor v S s r y)
include g

lemma lipschitz (hx : ordinary.Dom (x 3) 1) (hy : ordinary.Dom (y 3) 1)
    (f : Fleck (b.chart s y) (b.chart s x)) :
    ordinary.Dom (y - x) ‖b.chart s y - b.chart s x‖ := by
  have d := dom_seg fun _ m => (h.feedback (f.symm.seg m)).lower (by decide)
  have a : ordinary.Dom (b.tube.emb y - b.tube.emb x) ‖b.chart s y - b.chart s x‖ := by
    refine d.congr ?_
    evt [g.undo, h.undo] with i j
    exact congrArg₂ (· - ·) i.eq_of_nhds j.eq_of_nhds
  exact (b.pass.secant g.here h.here hy hx (f.dom a.of_ordinary)).trans a.norm

lemma chord (d : K.g.Dom (y - x) (shutter ^ 20)) :
    K.g.Dom
      (b.chart s y - b.chart s x - fderiv ℝ (b.chart s) (ixt u 0 T) (y - x))
      (shutter * ‖y - x‖) := by
  refine remainder_segment fun z m => ?_
  have i : b.Neighbor u T s t z := by
    refine ⟨h.toSight, ?_, ?_, h.warm⟩
    · unfold Ep.On
      evt [h.here, g.here, m] with u v a; exact (Span.box_convex ..).segment_subset u v a
    · simpa using (d.segment_left m).add h.tiny
  exact ⟨i.readable.uc.diff le_rfl,
    (i.chart_fd.key trivial).bilinear (Match.along _) (ContinuousLinearMap.id ℝ _)⟩

/-- On a tiny comparison scale, for bounded chart displacement (relative to
the comparison scale) and at bounded axis stamps, the linearization
at the axis gives the chart displacement up to power-small error. -/
lemma zoom_chord (hx : ordinary.Dom (x 3) 1) (hy : ordinary.Dom (y 3) 1)
    {δ : ℋ ℝ} (d : K.g.Dom δ (shutter ^ 20))
    (e : ordinary.Dom (b.chart s y - b.chart s x) δ) :
    ordinary.Dom (y - x) δ ∧
      Fleck (δ⁻¹ • (b.chart s y - b.chart s x))
        (fderiv ℝ (b.chart s) (ixt u 0 T) (δ⁻¹ • (y - x))) := by
  have f := Match.paid (p := True)
    ((e.of_ordinary.trans d).trans aperture)
  have q := (h.lipschitz g hx hy f.near).trans e.norm
  refine ⟨q, (Match.paid (p := True) ?_).near⟩
  have c := h.chord g (q.of_ordinary.trans d)
  refine ((Dom.refl (a := δ⁻¹) |>.smul c).trans ?_).congr
    (.all (by intro; rw [map_smul, smul_sub]))
  dominance only [q.of_ordinary (G := K.g)]

end Neighbor
end Book

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying
