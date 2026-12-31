module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Smoothing
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.API
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Convex.PartitionOfUnity
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Pressure and Nash iteration for the joint system

Joint pressure for the metric, stress and gauge-command system. Works at every trial correction near an approximate
solution, measuring corrections and residuals in the indicated weighted
spaces. Compare Mg and amendments Xi. Uses high-frequency adjoint
pressure (`Rig.Adj`); to that we supply elimination of low frequencies;
also cap elimination, where we use smoothing and parametrix from Cap.
Assuming failure of pressure
(`Scene.witness`), we'd have a normalized test `s`. Left part z has
a norm bound (`bass`); right part y, a dual bound (tests in the
`treble` gauge). Pairing against low data is negligible for both:
here the hypothesized lifting of macro variations at the approximate
solution is crucial; this is where we compare even to the trial
linearization. Then y is negligible against weak tests generated
by the non-principal parts of cap divergence. Thus high-frequency
adjoint pressure applies to z. We now recover full y by parametrix,
contradicting normalization.

* `Ready.play`: approximate linearized solver.
* `Nash`: local step `Cue.play_rate`, `Cue.advance`.
* `Approx.final_of_each`: saturation across regularity orders,
  returns (upgrade ordinary solved profile to full output including
  regularity via density).
* `Script.finish`: Nash iteration and convergence.
* `makeCorrection`: assembly of `CorrectionAPI`.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render hiding Slow
open SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra Filter Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped Quick

/-- An allowed pressure cost, larger than polynomial and slower than
a small power of `r⁻¹`. -/
structure Ticket [Zoom] [Depth] (M : Hy ℝ) : Prop where
  pos : Ev (0 < M)
  large : 1 ≺[poly] M
  slow : M * r ^ (0.001 : ℝ) ≺[poly] 1

namespace Concert

/-! ## Admissible tests -/

structure Tone (p : Hy ℕ) (α : Hy ℝ) (z : Hy Circle) (v : Hy (Duo VField)) : Prop where
  slick : Slick v
  tw : Ev (LoopTwist p z v)
  cap : Ev (∀ i, Cap α (v i))

structure Song (p : Hy ℕ) (α : Hy ℝ) (z : Hy Circle) (f : Hy (Duo Force)) : Prop where
  slick : Slick f
  tw : Ev (LoopTwist p z f)
  cap : Ev (∀ i, Cap α (f i).2)

structure Part (p : Hy ℕ) (α : Hy ℝ) (z : Hy Circle) (v : Hy (Duo Pack)) : Prop where
  slick : Slick v
  tw : Ev (LoopTwist p z v)
  cap : Ev (∀ i, Cap α (v i).2.1)

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [CdScale E]
  [AddCommGroup F] [Module ℝ F] [CdScale F]

lemma zipped {x : Hy (Duo E)} {y : Hy (Duo F)} (hx : Slick x) (hy : Slick y) :
    Slick (zip x y) :=
  slick_two.mpr (fun i => (hx.sheet i).prod (hy.sheet i))

lemma on_left {x : Hy (Duo (E × F))} (hx : Slick x) : Slick (left x) :=
  slick_two.mpr fun i => (hx.sheet i).fst

lemma on_right {x : Hy (Duo (E × F))} (hx : Slick x) : Slick (right x) :=
  slick_two.mpr fun i => (hx.sheet i).snd

end

section
variable {p : Hy ℕ} {α : Hy ℝ} {z : Hy Circle} {v v' : Hy (Duo VField)}
  {f f' : Hy (Duo Force)}

protected lemma Tone.zero : Tone p α z 0 :=
  ⟨.zero, .of_forall LoopTwist.zero, .of_forall fun _ => Cap.zero⟩

lemma Tone.song (h : Tone p α z v) : Song p α z (zip 0 v) :=
  ⟨zipped .zero h.slick, h.tw.mono fun e => LoopTwist.zero.prod e, h.cap⟩

protected lemma Tone.sub (h : Tone p α z v) (h' : Tone p α z v') :
    Tone p α z (v-v') :=
  ⟨h.slick.sub h'.slick, filter_all _ => (¡h.tw).sub ¡h'.tw,
    filter_all _ => fun i => ((¡h.cap) i).sub ((¡h'.cap) i)⟩

lemma Song.tone (h : Song p α z f) : Tone p α z (right f) :=
  ⟨on_right h.slick, h.tw.mono fun e => e.snd, h.cap⟩

protected lemma Song.sub (h : Song p α z f) (h' : Song p α z f') :
    Song p α z (f-f') :=
  ⟨h.slick.sub h'.slick, filter_all _ => (¡h.tw).sub ¡h'.tw,
    filter_all _ => fun i => ((¡h.cap) i).sub ((¡h'.cap) i)⟩

protected lemma Song.smul (h : Song p α z f) (a : Hy ℝ) :
    Song p α z (a • f) :=
  ⟨h.slick.smul a, filter_all _ => (¡h.tw).smul a, filter_all _ => fun i => ((¡h.cap) i).smul a⟩

end

/-- Sufficient to pose the solver. -/
structure Stage (p : Hy ℕ) (α : Hy ℝ) (B : Hy BlockField) (a : Hy Pack) : Prop where
  positive : Ev (0 < p)
  blocks : Slick B
  blockLoop : Ev (Loops p B)
  slick : Slick a
  loops : Ev (Loops p a)
  cap : Ev (Cap α a.2.1)
  stable : Ev (Stable a.1)

section
variable {p : Hy ℕ} {α : Hy ℝ} {B : Hy BlockField} {a : Hy Pack}
  (ha : Stage p α B a)
include ha

lemma Stage.song {z : Hy Circle} {v : Hy (Duo Pack)} (hv : Part p α z v) :
    Song p α z (beat B a v) :=
  ⟨slick_two.mpr fun i => ha.blocks.lin ha.slick (hv.slick.sheet i) ha.stable,
    let h : Ev (∀ i, CanAdd (v i)) := ev_forall.mpr fun i => (hv.slick.sheet i).canAdd
    filter_all _ => lin_twist ¡(ha.blocks.isCd 2) ¡ha.blockLoop ¡ha.loops ¡h ¡hv.tw,
    filter_all _ => fun i => lin_cap ¡ha.cap ((¡hv.cap) i)⟩

lemma Stage.play [z₀ : Zoom] [Depth] [Early] [Slow] [Cap.HighAPI] [CylAPI]
    {P : Hy (Gauge Pack)} {Q : Hy (Gauge Force)} {M : Hy ℝ}
    (hp : Ev (Pressure p α B a P Q M)) {n : ℕ} (hn : 5 ≤ n)
    (hd : Ev (Drop P (cd (n+3)))) (hQ : EvValid Q) :
    Ev (Play p α B a P Q M n) :=
  filter_all _ => (¡hp).play hn ¡ha.positive ¡(ha.blocks (n+2))
    ¡ha.blockLoop ¡(ha.slick (n+2)) ¡ha.loops ¡ha.stable ¡hd ¡hQ.ev

end

lemma left_metric (B : BlockField) (a : Pack) (v : Duo Tensor) :
    left (beat B a (zip v 0)) = fun i => Adj.lin a.1 B (v i) := by
  funext i
  simp only [left, beat, zip, Pi.zero_apply, lin_first, gaugeRow,
    Prod.fst_zero, Prod.snd_zero, sub_zero, Adj.lin]

lemma left_stress (B : BlockField) (a : Pack) (v : Duo Tensor) :
    left (beat B a (zip 0 (zip v 0))) = -v := by
  funext i
  simp only [left, beat, zip, Pi.zero_apply, lin_first, gaugeRow, sub_zero,
    (gaugeC_linear _).zero, (gaugeZ_linear _).zero, (gravLin_linear _).zero,
    add_zero, zero_sub, Pi.neg_apply]

section
variable [Zoom] [Depth]
  {q : Key} {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor} {B : Hy BlockField}
  {a x : Hy Pack}

/-- Trial problem about a perturbed operator. -/
structure Scene (q : Key) (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor) (B : Hy BlockField)
    (a x : Hy Pack) : Prop extends Ready p α g ref B a where
  trial : Trial ref α (q.w 200) x
  loopsX : Ev (Loops p x)

namespace Scene

variable (h : Scene q p α g ref B a x) {i : ℝ}
include h

lemma rim : Rim α := ⟨h.point.α_std, h.point.hα⟩

lemma blockLoop : Ev (Loops p B) := h.point.seeded.mono fun h => (loops_field _).mpr h.loop

variable [Early]

lemma shifted (hi : i ≤ 200) : Trial ref α (q.w i) x :=
  h.trial.lose (q.shift hi)

lemma critical_trial : Trial ref α (tw r 303) x :=
  h.trial.lose (q.low' (by norm_num) (by norm_num))

lemma p_bound : p ≲[poly] 1 :=
  (h.point.p_std.map (↑)).level_bound.mono (mac_subp.trans subp_poly)

variable [Slow]

lemma initial : Stage p α B a :=
  ⟨h.point.hp, h.point.b_slick, h.blockLoop, h.slick, h.loops, h.cap, h.signature.stable⟩

variable [Deep] [CylAPI]

lemma stage : Stage p α B (a+x) :=
  ⟨h.point.hp, h.point.b_slick, h.blockLoop, h.slick.add h.trial.slick,
    filter_all _ => (¡h.loops).add ¡h.loopsX,
    h.trial_cap h.trial, (h.signature_trial h.critical_trial.two).stable⟩

end Scene

abbrev site (q : Key) (p : Hy ℕ) (z : Hy Circle) (B : Hy BlockField) (ref : Hy Tensor)
    (d : Hy Pack) : Adj.Setup :=
  ⟨p, z, B, ref, d.1, q.N, q.J, q.m⟩

variable [Early] [Slow] [Deep] [CylAPI]

lemma Scene.world (h : Scene q p α g ref B a x) (z : Hy Circle) :
    Adj.World (site q p z B ref (a+x)) :=
  ⟨h.point.p_std, h.point.hp,
    filter_all _ => ⟨¡h.echoRef, (¡h.stage.loops).fst.echo, (¡h.blockLoop).echo⟩,
    ⟨h.point.b_bound, h.point.block_range⟩, h.stage.slick.fst.isCd 2, h.metric,
    h.nearby.mac_bound h.point, h.safe.smooth,
    h.rough h.critical_trial h.loopsX, q.hN, q.hj, q.hm⟩

lemma Scene.changes [GravityAPI] (h : Scene q p α g ref B a x) (z : Hy Circle) :
    Adj.Changes (site q p z B ref (a+x)) :=
  (h.world z).changes h.backdrop h.trial.slick.fst (.of_forall rfl) h.trial.x_bound

end

section

variable [Zoom] {q : Key} {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor} {B : Hy BlockField}
  {a x : Hy Pack} {C D : Hy ℝ}

lemma chime_est {u v : Hy (Duo Tensor)} (su : Slick u) (sv : Slick v)
    (h : ∀ i : Fin 2, pInt p (fun y => u i y ⬝ᵥ v i y) ≲[poly] C) :
    chime p u v ≲[poly] C :=
  let e : Ev _ := filter_all _ => chime.two p ¡(su 0) ¡(sv 0)
  by ugrow [e, h 0, h 1]

variable [Depth] [Early] [Slow] [CylAPI] (h : Scene q p α g ref B a x) {u v : Hy (Duo Tensor)}
include h

lemma Scene.xy (su : Slick u) (sv : Slick v)
    (hu : ∀ i : Fin 2, u i ≲g[poly, Spaces.X (met ref) (q.w 6)⁻¹] C)
    (hv : ∀ i : Fin 2, v i ≲g[poly, Y (met ref) (q.w 10)] D) :
    chime p u v ≲[poly] C*D := by
  refine chime_est su sv fun i => ?_
  exact (poly_kit.xy h.metric (q.mod 6).inv (q.mod 10) (hu i) (hv i)
    (q.dual (by norm_num)) dotProductB p).trans (by ugrow [h.p_bound])

lemma Scene.hh (su : Slick u) (sv : Slick v)
    (hu : ∀ i : Fin 2, u i ≲g[poly, H (1/2) (q.w 4.5)⁻¹] C)
    (hv : ∀ i : Fin 2, v i ≲g[poly, H (-1/2) (q.w 4.8)] D) :
    chime p u v ≲[poly] C*D := by
  refine chime_est su sv fun i => ?_
  exact (poly_kit.hh (q.mod 4.5).inv (q.mod 4.8) (hu i)
    (by simpa only [← neg_div] using hv i)
    (q.dual (by norm_num)) dotProductB p).trans (by ugrow [h.p_bound])

end

variable [Zoom] [Depth]

abbrev cost (q : Key) (ref : Hy Tensor) : Hy (Gauge Pack) := controlG ref (q.w 0)
abbrev seat (q : Key) (ref : Hy Tensor) : Hy (Gauge Force) := forceG ref (q.w 10)
abbrev bass (q : Key) (ref : Hy Tensor) : Hy (Gauge Tensor) := Spaces.X (met ref) (q.w 6)⁻¹
abbrev treble (q : Key) : Hy (Gauge VField) := H (-3/2) (q.w 4.8)

/-- Witness for pressure failure. -/
structure Counter (q : Key) (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a x : Hy Pack) (M : Hy ℝ) (z : Hy Circle) (f s : Hy (Duo Force)) :
    Prop extends Scene q p α g ref B a x where
  ticket : Ticket M
  fail : Ev (Failure p α B (a+x) (cost q ref) (seat q ref) M (bass q ref) (treble q) z f s)

variable {q : Key} {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor}
  {B : Hy BlockField} {a x : Hy Pack} {M : Hy ℝ}

lemma Scene.witness [Early] [Slow] [CylAPI] (h : Scene q p α g ref B a x)
    (hM : Ticket M)
    (hn : ¬ Ev (Pressure p α B (a+x) (cost q ref) (seat q ref) M)) :
    ∃ (z : Hy Circle) (f s : Hy (Duo Force)), Counter q p α g ref B a x M z f s := by
  have hc : Ev (∀ t, Polished t → (bass q ref).mem t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      Fine.x_mem (Slick.of_polished ht) (q.mod 6).inv h.metric
  have hd : Ev (Drop (treble q) (cd 0)) := by
    obtain ⟨_, b⟩ := q.climbs (i := 4.8) (n := 0+6) (by norm_num)
      (by linarith [(show (1000:ℝ) ≤ q.top by exact_mod_cast q.big)])
    exact b.drop_h (by norm_num)
  have hb : EvValid (bass q ref) := x_ok
  have e : Ev _ := filter_all _ => Failure.obtain_of_not ¡(ev_not.mpr hn)
    control_valid ¡hb.ev ¡hc ¡hd ¡hM.pos
  obtain ⟨z, e⟩ := ev_exists.mp e
  obtain ⟨f, e⟩ := ev_exists.mp e
  obtain ⟨s, e⟩ := ev_exists.mp e
  exact ⟨z, f, s, h, hM, e⟩

namespace Counter

variable {z : Hy Circle} {f s : Hy (Duo Force)}
  (h : Counter q p α g ref B a x M z f s)
include h

lemma target : Ev (TestForce p α z f) := h.fail.mono fun e => e.test
lemma sensor : Ev (Sensor p z s) := h.fail.mono fun e => e.sensor
lemma target_unit (i : Fin 2) : f i ≲g[poly, seat q ref] 1 :=
  .of_ball (h.fail.mono fun e => e.unit i)

lemma target_slick : Slick f := .of_polished (h.target.mono fun e => e.polish)
lemma sensor_slick : Slick s := .of_polished (h.sensor.mono fun e => e.polish)
lemma bass_bound (i : Fin 2) : left s i ≲g[poly, bass q ref] 1 :=
  .of_ball (h.fail.mono fun e => e.size.metric i)

variable {y : Hy (Duo VField)} {C : Hy ℝ}

lemma sub {u v : Hy (Duo Force)} (hu : Slick u) (hv : Slick v) :
    Ev (ping p s (u-v) = ping p s u - ping p s v) :=
  filter_all _ => ping.sub p ¡(h.sensor_slick 0) ¡(hu 0) ¡(hv 0)

lemma sub_right {u v : Hy (Duo VField)} (hu : Slick u) (hv : Slick v) :
    Ev (chime p (right s) (u-v) = chime p (right s) u - chime p (right s) v) :=
  filter_all _ => chime.sub p ¡(on_right h.sensor_slick 0) ¡(hu 0) ¡(hv 0)

variable [Early] [Slow] [CylAPI] [Cap.HighAPI]

lemma treble_bound (hy : Tone p α z y)
    (hc : ∀ i : Fin 2, y i ≲g[poly, treble q] C) :
    chime p (right s) y ≲[poly] C := by
  obtain ⟨n, b⟩ := (q.heavy (i := 4.8) (by norm_num)).crest
  have hd : Ev (Drop (cd (n+6)) (treble q)) := b.drop_h (by norm_num)
  obtain ⟨D, hd', hd''⟩ := (two_iff h_ok).mpr hc
  have e : Ev _ := filter_all _ =>
    (¡h.fail).size.readback ¡h.sensor ¡h.point.hα ¡hd ¡(hy.slick _) ¡hy.tw ¡hy.cap ¡hd'
  ugrow [e, hd'']

lemma bill {u : Hy (Duo Force)} (hu : Song p α z u)
    (hc : ∀ i : Fin 2, u i ≲g[poly, seat q ref] C) :
    ping p s u ≲[poly] C := by
  have l := h.xy (on_left h.sensor_slick) (on_left hu.slick) h.bass_bound
    (fun i => (force_iff.mp (hc i)).1)
  have r := h.treble_bound hu.tone (fun i =>
    (force_iff.mp (hc i)).2.hMono (q.shift (by norm_num)))
  unfold ping
  ugrow [l, r]

variable [Deep]

lemma hush {v : Hy (Duo Pack)} (hv : Part p α z v)
    (hc : ∀ i : Fin 2, v i ≲g[poly, cost q ref] 1) :
    ping p s (beat B (a+x) v) ≲[poly] M⁻¹ := by
  obtain ⟨n, b⟩ := q.heavy₀.crest
  have hd := b.drop_control h.metric (q.mod 0)
  obtain ⟨D, hd', hd''⟩ := (two_iff control_ok).mpr hc
  have e : Ev _ := filter_all _ =>
    (¡h.fail).tested ¡h.point.hα ¡(h.stage.blocks 2) ¡(h.stage.slick 2)
      ¡h.stage.stable (show 2 ≤ n+6 by omega) ¡hd ¡(hv.slick _) ¡hv.tw ¡hv.cap ¡hd'
  ugrow [e, hd'']

/-! ### Low elimination

First, testing at lifted variations gives a rate against macro variations.
Using the macro solver we get a rate against low forces. The quantitative
rate will let us smooth (for the y component) at superpolynomial frequency.
-/

variable [LayerAPI] [GravityAPI]

lemma low_variation {v : Hy (Duo Pack)} {k : Hy (Duo Force)}
    (ht : Ev (LoopTwist p z v)) (hc : Ev (∀ i, Cap α (v i).2.1))
    (hb : ∀ n : ℕ, Ev (cd n v 1))
    (hk : Song p α z k)
    (he : Ev (∀ i, lin B (whole B g) (v i) = k i)) :
    ping p s k ≲[poly] M⁻¹ := by
  obtain ⟨u, hu, hu', hu'', c, d⟩ := h.lifts z v ht hc hb
  have test : Part p α z u := ⟨hu, hu', hu''⟩
  have lp := h.stage.song test
  have lm := h.initial.song test

  -- Test on actual operator
  have hp := h.hush test (fun i => q.control (fun n => c n i) 0)

  -- Move to approximate-solution operator
  have hmp := h.bill (lp.sub lm) (C := r ^ (0.29 : ℝ)) (by
    intro i
    let w := q.up 20
    have tx : Trial ref α (w.w 0) x := h.trial.lose (q.up_left (by norm_num))
    have sec := h.secant tx .zero (by simpa only [sub_zero] using tx.small)
      (hu.sheet i) (hu''.mono fun e => e i) (w.control (fun n => c n i) 0)
    simp only [add_zero] at sec
    exact (force_mono sec (q.up_right (by norm_num))).trans (by ugrow [r_pos]))

  -- Test lifted variation
  have hmk := h.bill (lm.sub hk) (C := r ^ (0.001 : ℝ)) (fun i =>
    (q.force (fun n => d n i) 10).congr
      (filter_all _ => congrArg (_ - ·) ((¡he) i)))

  ugrow [hp, hmp, hmk, h.sub lp.slick lm.slick, h.sub lm.slick hk.slick, h.ticket.slow,
    h.ticket.pos, r_lt, r_pos]

variable [MacroAPI]

lemma quiet_low {k : Hy (Duo Force)} (hk : Song p α z k)
    (hc : ∀ n : ℕ, k ≲g[poly, cd n] M ^ (0.2 : ℝ)) :
    ping p s k ≺[poly] 1 := by
  let D : Hy ℝ := M ^ (-0.5 : ℝ)
  have hm := h.ticket.large
  have hpos := h.ticket.pos
  have song := hk.smul D
  have small (n : ℕ) : D • k ≲g[subp, cd n] M ^ (-0.1 : ℝ) := by
    obtain ⟨d, e, hd⟩ := cd_ok.smul (by ugrow [] : D ≲[poly] D) (hc n)
    have hd' : Ev (d ≤ M ^ (-0.1 : ℝ)) := by unfold D at hd; ugrow [hm, hpos, hd]
    exact .of_ball (filter_all _ => cd_valid.mono ¡e ¡hd')
  obtain ⟨_, ht, cap, eq, cost⟩ := MacroAPI.twisted h.point song.tw song.cap small
  have hp := h.low_variation ht cap (fun n => by
    obtain ⟨d, e, hd⟩ := (cost n).mono subp_poly
    have hd' : Ev (d ≤ 1) := by ugrow [hm, hpos, hd]
    exact filter_all _ => cd_valid.mono ¡e ¡hd') song eq
  simp only [ping.scale, D] at hp
  ugrow [hp, hm, hpos]

lemma treble_soft (hy : Tone p α z y)
    (hc : ∀ i : Fin 2, y i ≲g[poly, H (-1/2) (q.w 4)] 1) :
    chime p (right s) y ≺[poly] 1 := by
  obtain ⟨v, ht, hv, cap, d, ε, he, he'⟩ := h.rim.vector
    (M := M ^ (0.2 : ℝ)) (by ugrow [h.ticket.pos]) (by ugrow [h.ticket.pos, h.ticket.large])
    hy.tw hy.slick hy.cap hc
  have l : Tone p α z v := ⟨.of_polished hv, ht, cap⟩
  have lo : chime p (right s) v ≺[poly] 1 := by
    have e := h.quiet_low l.song (fun n => cd_two_iff.mpr fun i =>
      cd_prod_iff.mpr ⟨cd_ok.zero, cd_two_iff.mp (d n) i⟩)
    change chime p (left s) 0 + chime p (right s) v ≺[poly] 1 at e
    simpa only [chime.zero, zero_add] using e
  ugrow [lo, h.treble_bound (hy.sub l) he', he, h.sub_right hy.slick l.slick]

/-- Reduce full cap row to principal cap divergence, allowed also to
subtract any smoothing/model error (soft). -/
lemma listen {v : Hy (Duo Pack)}
    (hv : Part p α z v) (hy : Tone p α z y)
    (hu : ∀ i : Fin 2, v i ≲g[poly, cost q ref] 1)
    (hc : ∀ i : Fin 2, CapCost α (q.w 4) (v i) 1)
    (he : ∀ i : Fin 2, divert 0 (v i).2.1 - y i ≲g[poly, H (-1/2) (q.w 4)] 1) :
    chime p (left s) (left (beat B (a+x) v)) + chime p (right s) y ≺[poly] 1 := by
  have u := (h.initial.song hv).tone
  have u' := (h.stage.song hv).tone
  have w := q.heavy (i := 4) (by norm_num)
  have lo := h.treble_soft (u.sub hy) (fun i =>
    (h_ok.add (h.tail_soft w (hc i)).bound (he i)).congr
      (.of_forall (sub_add_sub_cancel ..)))
  have hi := h.treble_bound (u'.sub u) (fun i =>
    (h.tail_change w (h.shifted (by norm_num)) (hc i)).bound.hMono
      (q.loose (by norm_num)))
  have e := h.hush hv hu
  have I : Ev (chime p (left s) (left (beat B (a+x) v)) + chime p (right s) y =
      ping p s (beat B (a+x) v) - chime p (right s) (right (beat B a v) - y)
        - chime p (right s) (right (beat B (a+x) v) - right (beat B a v))) := by
    filter_upwards [h.sub_right u.slick hy.slick, h.sub_right u'.slick u.slick] with _ eu eu'
    rw [eu, eu', ping]
    abel
  ugrow [lo, hi, I, e,
    h.ticket.pos, h.ticket.large, r_pos, h.ticket.slow]

/-! ### Metric-only tests and high-frequency adjoint estimate -/

lemma weak : Adj.Weak (site q p z B ref (a+x)) (left s) := by
  refine ⟨⟨h.sensor.mono (fun e i => (e.polish.sheet i).fst.smooth),
    h.sensor.mono fun e => e.tw.fst⟩, h.bass_bound, ?_, ?_⟩
  · intro v hv hc
    have vs : Slick v := slick_two.mpr fun i n => (hc n i).mem
    have vt : Ev (LoopTwist p z v) := hv.twist
    have k : Song p α z (zip v 0) :=
      ⟨zipped vs .zero, vt.mono (fun e => e.prod .zero), .of_forall fun _ => Cap.zero⟩
    have l := h.quiet_low k fun n => cd_two_iff.mpr fun i =>
      cd_prod_iff.mpr ⟨(hc n i).trans (by ugrow [h.ticket.large, h.ticket.pos]), cd_ok.zero⟩
    change chime p (left s) v + chime p (right s) 0 ≺[poly] 1 at l
    simp only [chime.zero, add_zero] at l
    exact l
  · intro v hv hx hh
    have vs : Slick v := .of_polished
      (filter_all _ => polished_of_twists ¡h.point.hp ¡hv.twist ¡hv.cd)
    have vt : Ev (LoopTwist p z v) := hv.twist
    have k : Part p α z (zip v 0) :=
      ⟨zipped vs .zero, vt.mono (fun e => e.prod .zero), .of_forall fun _ => Cap.zero⟩
    have l := h.listen k .zero (fun i => control_iff.mpr ⟨hx i, h_ok.zero, h_ok.zero⟩)
      (fun i => .first ⟨vs.sheet i, hh i⟩) (fun _ =>
        h_ok.zero.congr (.of_forall (by
          intro; change 0 = divert 0 0 - 0
          rw [(divert_linear _).zero, sub_zero])))
    simp only [chime.zero, add_zero, left_metric] at l
    exact l

variable [Adj.API]

lemma decay : Adj.Decay (site q p z B ref (a+x)) (left s) :=
  Adj.API.decay (h.world z) (h.changes z) h.weak

/-! ### Back through the cap -/

open Buff

lemma treble_decay (hy : Ev (ProbeVec p α z y))
    (hc : ∀ i : Fin 2, y i ≲g[poly, treble q] 1) :
    chime p (right s) y ≺[poly] 1 := by
  let t : Tone p α z y := ⟨.of_polished (hy.mono fun e => e.polish),
    hy.mono fun e => e.tw, hy.mono fun e => e.cap⟩
  let v : Hy (Duo Tensor) := fun i => pump α (y i)
  have cap : Ev (∀ i, Cap α (v i)) :=
    filter_all _ => fun i =>
      (pipe ¡h.point.hα).cap (((¡hy).polish.sheet i).smooth.of_le bot_le) ((¡hy).cap i)
  have tv : Ev (LoopTwist p z v) :=
    filter_all _ => pump_twists ¡h.point.hα ¡t.tw
  have sv : Slick v := slick_two.mpr fun i => .of_polished
    (filter_all _ => pump_polished ¡h.point.hα ((¡hy).polish.sheet i))
  have hv (i : Fin 2) : v i ≲g[poly, H (-1/2) (q.w 4.8)] 1 := by
    rw [show (-1/2 : ℝ) = (-3/2) + 1 by norm_num]
    exact h.rim.pump_cost (q.mod 4.8) (hc i)

  have he (i : Fin 2) :
      divert 0 (v i) - y i ≲g[poly, H (-1/2) (q.w 4)] 1 := by
    obtain ⟨n, b⟩ := (q.heavy (i := 4) (by norm_num)).crest
    obtain ⟨_, e, c⟩ := h.rim.pump_error (t.slick.sheet i) (hc i) (n+6)
    exact ((b.to_h (by norm_num) (.of_ball e)).mono subp_poly).trans c

  have k : Part p α z (zip 0 (zip v 0)) := ⟨zipped .zero (zipped sv .zero),
    tv.mono fun e => LoopTwist.zero.prod (e.prod .zero), cap⟩
  have l := h.listen k t
    (fun i => control_iff.mpr ⟨x_ok.zero, (hv i).hMono (q.shift (by norm_num)), h_ok.zero⟩)
    (fun i => .second ⟨sv.sheet i, (hv i).hMono (q.shift (by norm_num))⟩
      (cap.mono fun e => e i))
    he
  simp only [left_stress] at l

  obtain ⟨C, e, c⟩ := (two_iff h_ok).mpr h.decay.h
  have r := h.hh (on_left h.sensor_slick) sv.neg
    (C := C) (fun i => .of_ball (e.mono fun e => e i))
    (fun i => h_ok.neg (hv i))
  ugrow [l, r, c]

lemma absurd : False := by
  -- Improve all parts of the normalizer.
  have d : left s ≺₀g[poly, two (bass q ref)] 1 :=
    (two_iff x_ok).mpr h.decay.x
  obtain ⟨C, e, c⟩ := d
  have ht : Ev (ping p s f ≤ 1/2) := by
    have ht' : Ev (ProbeVec p α z (right f)) := h.target.mono fun u =>
      ⟨u.tw.snd, u.polish.right', u.cap⟩
    have r := h.treble_decay ht' (fun i =>
      (force_iff.mp (h.target_unit i)).2.hMono (q.shift (by norm_num)))
    have l := h.xy (on_left h.sensor_slick) (on_left h.target_slick)
      (C := C) (fun i => .of_ball (e.mono fun e => e i))
      (fun i => (force_iff.mp (h.target_unit i)).1)
    unfold ping
    ugrow [l, r, c]
  have hp : Ev (∀ t, ProbeVec p α z t → two (treble q) t 1 →
      |chime p (right s) t| ≤ 1/2) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun hy => ev_imp.mpr fun hc => ?_
    ugrow [h.treble_decay hy (fun i => .of_ball (hc.mono fun e => e i))]
  have hv : EvValid (two (bass q ref)) := two_ok x_ok
  have hb : Ev (C ≤ 1/2) := by ugrow [c]
  exact ev_const.mp (filter_all _ =>
    (¡h.fail).high ⟨(¡hv.ev).mono ¡e ¡hb, ¡hp, ¡ht⟩)

end Counter

variable [Early] [Slow] [Deep] [Cap.HighAPI] [CylAPI] [LayerAPI] [GravityAPI]
  [MacroAPI] [Adj.API]

lemma Scene.pressure (h : Scene q p α g ref B a x) (hM : Ticket M) :
    Ev (Pressure p α B (a+x) (cost q ref) (seat q ref) M) := by
  by_contra hn
  obtain ⟨_, _, _, hh⟩ := h.witness hM hn
  exact hh.absurd

lemma Scene.play (h : Scene q p α g ref B a x) (hM : Ticket M)
    {n : ℕ} (hsmall : 5 ≤ n) (hn : n + 10 ≤ q.top) :
    Ev (Play p α B (a+x) (cost q ref) (seat q ref) M n) := by
  have le : n + 3 + 6 ≤ q.top := by omega
  obtain ⟨_, c⟩ := q.climbs (i := 0) (n := n+3+6) (by norm_num)
    (by rw [add_zero]; exact_mod_cast le)
  exact h.stage.play (h.pressure hM) hsmall c.drop_control force_ok

end Concert

/-! ## Putting back twists, regularity and density -/

namespace Play

variable {p : ℕ} {α : ℝ} {B : BlockField} {x : Pack}
  {P : Gauge Pack} {Q : Gauge Force} {M : ℝ} {n : ℕ} (h : Play p α B x P Q M n)
include h

lemma reachable {l : ℕ} (hd : Drop (cd l) Q) :
    Reachable p α B x n := by
  intro z f hf ε he
  obtain ⟨d, qd⟩ := (duo_drop hd).mem (hf.polish l)
  have v := (duo_drop hd).tgt
  obtain ⟨_, hw, _, hw'⟩ := h z f hf (max 1 d) (by positivity)
    (v.mono qd (le_max_right ..)) ε he
  exact ⟨_, hw, hw'⟩

lemma real {f : Force} (hc : Polished f) (hl : Loops p f) (hs : Cap α f.2)
    {d : ℝ} (hp : 0 < d) (hd : Q f d) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Pack, Polished v ∧ Loops p v ∧ Cap α v.2.1 ∧ P v (M*d) ∧ cd n (lin B x v - f) ε := by
  have t : TestForce p α 1 (fun _ => f) :=
    ⟨twist_one.mpr fun _ => hl, Polished.two fun _ => hc, fun _ => hs⟩
  obtain ⟨v, w, w', w''⟩ := h _ _ t d hp (fun _ => hd) ε he
  exact ⟨v 0, w.polish.sheet 0, twist_one.mp w.tw 0, w.cap 0, w' 0, w'' 0⟩

end Play

section
open Concert
variable [Zoom] [Depth] [Early] [Slow] [Deep] [Cap.HighAPI] [CylAPI]
  [LayerAPI] [GravityAPI] [MacroAPI] [Adj.API]
  {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor} {B : Hy BlockField} {a x : Hy Pack}
  {M : Hy ℝ} (h : Ready p α g ref B a) (hl : Ev (Loops p x)) (hM : Ticket M)
include h hl hM

/-- High order tests can be hit to arbitrary fixed accuracy. -/
lemma Ready.reachable (hx : ∀ n : ℕ, Trial ref α (tw r n) x) {n : ℕ} (hn : 5 ≤ n) :
    Ev (Reachable p α B (a+x) n) := by
  let q := Key.high n
  obtain ⟨_, hi⟩ := q.higher 200 poly
  have s : Scene q p α g ref B a x := ⟨h, (hx _).lose hi, hl⟩
  have y := s.play hM hn (by simp [q, Key.top, Key.high])
  obtain ⟨_, c⟩ := (q.heavy (i := 10) (by norm_num)).crest
  exact filter_all _ => (¡y).reachable ¡(c.drop_force (g := ref))

/-- Solving to an arbitrary cd tolerance with poly-weighted norms. -/
lemma Ready.play {q : Key} (hx : Trial ref α (q.w 200) x)
    {n : ℕ} (hsmall : 5 ≤ n) (hn : n + 10 ≤ q.top)
    {f : Hy Force} {ε d : Hy ℝ}
    (hf : Ev (Polished f ∧ Loops p f ∧ Cap α f.2))
    (hd : Ev (0 < d)) (he : Ev (0 < ε))
    (hb : f ≲g[poly, forceG ref (q.w 10)] d) :
    ∃ v : Hy Pack, Ev (Polished v ∧ Loops p v ∧ Cap α v.2.1) ∧
      v ≲g[poly, controlG ref (q.w 0)] M*d ∧
      lin B (a+x) v - f ≲g[subp, cd n] ε := by
  have s : Scene q p α g ref B a x := ⟨h, hx, hl⟩
  obtain ⟨c, hg, hc⟩ := hb
  have hpos : Ev (0 < c+d) :=
    filter_all _ => add_pos_of_nonneg_of_pos (force_valid.nonneg ¡hg) ¡hd
  have y : Ev _ := filter_all _ =>
    (¡(s.play hM hsmall hn)).real (¡hf).1 (¡hf).2.1 (¡hf).2.2 ¡hpos
      (force_valid.mono ¡hg (le_add_of_nonneg_right (¡hd).le)) ¡he
  obtain ⟨_, e⟩ := ev_exists.mp y
  exact ⟨_, e.mono (fun h => ⟨h.1, h.2.1, h.2.2.1⟩),
    ⟨_, e.mono (fun h => h.2.2.2.1), by ugrow [hc]⟩, .of_ball (e.mono (fun h => h.2.2.2.2))⟩

end

/-! ## Pointwise estimates for Nash steps

At iteration scale `n`, use a high gauge, paid by the invariant `InTune`.
Smooth to `N/r` where `N=n^1.5` is the next scale. Price of smoothing and
high tail by the estimates in `Smoothing`; restore a Pack increment
at the next scale using the pressure result above. All gauges keep the
top regularity constant (through evolution of n); the ratios across
the bend of the weights give the smoothing estimates we need. For
the solve we move the bend additionally to have some shifts to spend.

We don't patch the smoothings or the linearized equation on smoothed
data; patch a convex budget and recheck improvement. Here are the
pointwise budgets with slack; patching and actual limiting in `Nash`. -/

namespace Nash

/-- Correction candidate. -/
structure Part (p : ℕ) (α : ℝ) (x : Pack) : Prop where
  polished : Polished x
  loops : Loops p x
  cap : Cap α x.2.1

namespace Part

variable {p : ℕ} {α : ℝ} {x y : Pack}

protected lemma zero : Part p α 0 := ⟨.zero, .zero, Cap.zero⟩

protected lemma add (h : Part p α x) (k : Part p α y) : Part p α (x+y) :=
  ⟨h.polished.add k.polished, h.loops.add k.loops, h.cap.add k.cap⟩

protected lemma smul (h : Part p α x) (a : ℝ) : Part p α (a • x) :=
  ⟨h.polished.smul a, h.loops.smul a, h.cap.smul a⟩

end Part

abbrev nextScale (n : ℝ) : ℝ := n ^ (1.5 : ℝ)

/-- High gauges for order j. Use shift −100 for residuals. -/
abbrev scale (δ : ℝ) (j : ℕ) (n : ℝ) (i : ℝ) : ℝ → ℝ :=
  wt δ n (j+200:ℕ) (20000:ℕ) i

/-- Invariant. Current pack is base+preliminary+correction x;
d is the initial budget, enlarged a bit from the residual size. -/
structure InTune (δ : ℝ) (j : ℕ) (n d : ℝ) (p : ℕ) (α : ℝ)
    (ref : Tensor) (B : BlockField) (a u x : Pack) : Prop extends Part p α x where
  bound : controlG ref (scale δ j n 0) x (d - d*n⁻¹)
  residual : forceG ref (scale δ j n (-100)) (res B (a+(u+x))) (d*n^(-5000:ℝ))

/-- Budget for the increment. The linearization here is at the actual
current Pack `t`, not the trial used in the solve. This is the budget
to patch. -/
structure Rate (δ : ℝ) (j : ℕ) (n d : ℝ) (p : ℕ) (α : ℝ)
    (ref : Tensor) (B : BlockField) (t v : Pack) : Prop extends Part p α v where
  pin : res B t = 0 → v = 0
  cost : controlG ref (scale δ j (nextScale n) 0) v (d*n^(-4500:ℝ))
  linear : forceG ref (scale δ j (nextScale n) (-100))
    (res B t + lin B t v) (d*n^(-9000:ℝ))

section

variable {j : ℕ} {n : Hy ℝ}

def main (hj : 1000 ≤ j) (hn : Ev (1 ≤ n)) : Key :=
  ⟨j+200, 20000, n, hj.trans (Nat.le_add_right ..), by decide, hn⟩

def bend (hj : 1000 ≤ j) (hn : Ev (1 ≤ n)) : Key :=
  ⟨j, 20200, n, hj, by decide, hn⟩

/-- An order topping both. -/
def ceiling (j : ℕ) : ℕ := j + 200 + 20000

variable [Zoom] [Depth] [Early] [Slow]

/-- For continuity in the high gauges. -/
lemma crest (hn : Ev (1 ≤ n)) {i : ℝ} (hi : i ≤ 0) :
    Crest (scale r j n i) (ceiling j) := by
  refine crest_wt hn (by positivity) ?_
  rw [add_right_comm, ← Nat.cast_add]
  exact add_le_of_nonpos_right hi

end

variable [Zoom] [Depth]

lemma ticket [Early] [Slow] [Deep] : Ticket long :=
  ⟨long_tick.1, long_tick.2.1, by tempo [long_tick]⟩

/-- Total correction budget. -/
abbrev fund (ρ : Hy ℝ) : Hy ℝ := long^(8000:ℝ)*ρ

structure Funded (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  small : d ≲[poly] r ^ (1.8 : ℝ)

/-- Local data for a step. -/
structure Cue (j : ℕ) (n d : Hy ℝ) (p : Hy ℕ) (α : Hy ℝ) (g ref : Hy Tensor)
    (B : Hy BlockField) (a u x : Hy Pack) : Prop extends Ready p α g ref B a where
  funded : Funded d
  index : 1000 ≤ j
  since : Ev (long ≤ n)
  prelim (q : Key) (i : ℝ) : Trial ref α (q.w i) u
  loopsU : Ev (Loops p u)
  tune : Ev (InTune r j n d p α ref B a u x)

namespace Cue

variable {j : ℕ} {n d : Hy ℝ} {p : Hy ℕ} {α : Hy ℝ} {g ref : Hy Tensor}
  {B : Hy BlockField} {a u x : Hy Pack} (h : Cue j n d p α g ref B a u x)
include h

local notation "N" => n ^ (1.5 : ℝ)
local notation "wx" => scale r j n
local notation "wy" => scale r j N

local notation "t" => a+(u+x)

lemma res_err :
    res B (t) ≲g[poly, forceG ref (wx (-100))] d*n^(-5000:ℝ) :=
  .of_ball (h.tune.mono fun e => e.residual)

lemma loops_now : Ev (Loops p (t)) :=
  filter_all _ => (¡h.loops).add ((¡h.loopsU).add (¡h.tune).loops)

variable [Early] [Slow] [Deep]

lemma huge : 1 ≺[poly] n := by ugrow [long_tick, h.since]
lemma one : Ev (1 ≤ n) := by ugrow [long_tick, h.since]

lemma le_next : Ev (n ≤ N) := by ugrow [h.huge, h.one]

lemma one' : Ev (1 ≤ N) := filter_all _ => (¡h.one).trans ¡h.le_next

lemma decays (i : ℝ) : Ev (Weaker (wy i) (wx i)) :=
  filter_all _ => Weaker.step (¡r_pos).le ¡h.one ¡h.le_next (by positivity)

lemma bound : x ≲g[poly, controlG ref (wx 0)] d :=
  ⟨_, h.tune.mono (fun e => e.bound), by ugrow [h.one]⟩

lemma trial_now : Trial ref α (wy 0) (u+x) :=
  (h.prelim (main h.index h.one') 0).add
    ⟨.of_polished (h.tune.mono fun e => e.polished), h.tune.mono (fun e => e.cap),
      (control_mono h.bound (Loses.of_weaker (h.decays 0))).trans
        (by ugrow [h.funded.small, r_lt, r_pos])⟩

lemma slick_now : Slick (t) := h.slick.add h.trial_now.slick

variable [CylAPI]

lemma stable_now : Ev (Stable (t).1) :=
  (h.signature_trial (h.trial_now.lose
    ((main h.index h.one').low' (by norm_num) (by norm_num)))).stable

variable [LayerAPI] [GravityAPI]

/-- The patched budget suffices to advance. -/
lemma advance {v : Hy Pack} (hv : Ev (Rate r j n d p α ref B (t) v)) :
    Ev (InTune r j (N) d p α ref B a u (x+v)) := by
  let q := main h.index h.one'
  have dv : u+(x+v) - (u+x) ≲g[poly, controlG ref (wy 0)] d*n^(-4500:ℝ) :=
    .of_ball (hv.mono fun e => by rw [← add_assoc, add_sub_cancel_left]; exact e.cost)
  have tv : Trial ref α (wy 0) (u+(x+v)) := by
    have e : Trial ref α (wy 0) v := ⟨.of_polished (hv.mono fun e => e.polished),
      hv.mono (fun e => e.cap), ⟨_, hv.mono (fun e => e.cost),
        by ugrow [h.funded.small, h.one, r_pos, r_lt]⟩⟩
    simp only [← add_assoc]
    exact h.trial_now.add e
  have rem := force_mono (h.remainder (q := q) tv h.trial_now dv)
    (q.shift (i := -100) (by norm_num))
  have lin : res B (t) + lin B (t) v ≲g[poly, forceG ref (wy (-100))] d*n^(-9000:ℝ) :=
    .of_ball (hv.mono fun e => e.linear)
  have err : res B (a+(u+(x+v))) ≲g[poly, forceG ref (wy (-100))] d*n^(-9000:ℝ) :=
    (force_ok.add (rem.trans (by ugrow [h.funded.small, r_pos, r_lt, h.one])) lin).congr
      (.of_forall (by intro; rw [add_sub_add_left_eq_sub, add_sub_cancel_left]; abel))
  obtain ⟨e, he, he'⟩ := err
  have e' : Ev (e ≤ d*(N)^(-5000:ℝ)) := by ugrow [he', h.funded.pos, h.huge, h.one]
  have b : Ev (d*(N)⁻¹ + d*n^(-4500:ℝ) ≤ d*n⁻¹) := by
    ugrow [h.funded.pos, h.huge, h.one]
  filter_upwards [hv, h.tune, h.decays 0, he, e', b] with _ v now wk err e' b
  exact ⟨now.toPart.add v.toPart,
    control_valid.mono (control_valid.add (wk.control now.bound) v.cost)
      (by linarith only [b]), force_valid.mono err e'⟩

variable [Cap.HighAPI] [MacroAPI] [Adj.API]

lemma play_rate :
    Ev (∃ v, Rate r j n (d/2) p α ref B (t) v) := by
  have hp := h.funded.pos
  have cn : Ev (0 < d/2*n^(-4500:ℝ)) := by ugrow [h.one, hp]
  have rn : Ev (0 < d/2*n^(-9000:ℝ)) := by ugrow [h.one, hp]
  by_cases hz : Ev (res B (t) = 0)
  · exact filter_all _ => ⟨0, .zero, fun _ => rfl, control_valid.zero_of_nonneg (¡cn).le, by
      rw [lin_zero, add_zero, ¡hz]; exact force_valid.zero_of_nonneg (¡rn).le⟩

  let q := main h.index h.one'
  let w := bend h.index h.one'
  have rim : Rim α := ⟨h.point.α_std, h.point.hα⟩

  -- Smooth x to obtain the trial to use in the linearization.
  obtain ⟨y, yp, cy, dy⟩ := (budget_iteration h.one h.le_next
    (show (200:ℝ) ≤ 200 + 0 by norm_num)).pack
    h.metric rim h.point.hp (.of_polished (h.tune.mono fun e => e.polished))
    (h.tune.mono fun e => e.loops) (h.tune.mono fun e => e.cap) h.bound
  have ty : Trial ref α (w.w 200) (u+y) :=
    (h.prelim w 200).add ⟨.of_polished (yp.mono fun e => e.1),
      yp.mono (fun e => e.2.2), cy.trans (by ugrow [h.funded.small, r_pos, r_lt])⟩
  have ly : Ev (Loops p (u+y)) :=
    filter_all _ => (¡h.loopsU).add (¡yp).2.1

  -- Smooth negative residual.
  have rr := h.point.b_slick.res h.slick_now h.stable_now
  have rl : Ev (Loops p (-res B (t))) :=
    filter_all _ => (res_loops ((loops_field _).mpr (¡h.point.seeded).loop) ¡h.loops_now).neg
  have rc : Ev (Cap α (-res B (t)).2) := by
    have k := h.trial_cap h.trial_now
    exact filter_all _ => (res_cap ¡k).neg
  obtain ⟨f, fp, cf, df⟩ := (budget_iteration h.one h.le_next
    (show (10:ℝ) ≤ 200 + (-100) by norm_num)).force
    h.metric rim h.point.hp rr.neg rl rc (force_ok.neg h.res_err)
  simp only [one_mul] at cf

  obtain ⟨v, vp, cv, dv⟩ := h.play ly ticket ty (n := j+140+20000+6) (by omega)
    (by change _ ≤ j+20200; omega) fp
    (by ugrow [hp, h.one]) (ε := d*n^(-10000:ℝ)) (by ugrow [hp, h.one]) cf
  have cu : v ≲g[poly, controlG ref (wy 0)] d*n^(-4699:ℝ) :=
    (control_weight cv (solve_iteration h.one' j 20000)).trans
      (by ugrow [h.one, h.since, ticket.pos])

  have cr : Crest (wy (-100)) (j+140+20000) :=
    q.crest (by change ((j+200+20000:ℕ):ℝ) + _ ≤ _; push_cast; linarith)
  have ef := (cr.to_force (g := ref) dv).mono subp_poly
  have uv : Trial ref α (wy 0) (u+y) := by
    refine ⟨ty.slick, ty.cap, ?_⟩
    have z := control_ok.sub h.trial_now.small (dy.trans (by
      norm_num
      ugrow [h.funded.small, h.one, r_pos, r_lt]))
    exact z.congr (.of_forall (by intro; abel))

  -- Bring the linearization back.
  have diff := force_mono (h.secant (q := q) h.trial_now uv
    (dy.congr (.of_forall (by intro; abel)))
    (.of_polished (vp.mono fun e => e.1)) (vp.mono fun e => e.2.2) cu)
    (q.shift (i := -100) (by norm_num))

  have err : res B (t) + lin B (t) v
      ≲g[poly, forceG ref (wy (-100))] d*n^(-10000:ℝ) := by
    have e := force_ok.sub ef (df.trans (by push_cast; ugrow [h.one]))
    exact (force_ok.add e (diff.trans (by
      push_cast; ugrow [h.one, h.funded.small, r_pos, r_lt]))).congr (.of_forall (by intro; abel))

  obtain ⟨c, hc, hc'⟩ := cu
  obtain ⟨e, he, he'⟩ := err
  have l : Ev (c ≤ d/2*n^(-4500:ℝ)) := by ugrow [h.one, hp, h.huge, hc']
  have l' : Ev (e ≤ d/2*n^(-9000:ℝ)) := by ugrow [h.one, hp, h.huge, he']
  exact filter_all _ => ⟨v, ⟨(¡vp).1, (¡vp).2.1, (¡vp).2.2⟩,
    fun hz' => ((¡(ev_not.mpr hz)) hz').elim, control_valid.mono ¡hc ¡l, force_valid.mono ¡he ¡l'⟩

end Cue

/-- Targeting fixed regularity initially. -/
structure Finish (p : ℕ) (α δ d : ℝ) (K : Set Param)
    (ref : Param → Tensor) (B : Param → BlockField) (a u v : Param → Pack) (n : ℕ) : Prop where
  cont : GCont (cd n) K v
  loops : ∀ t ∈ K, Loops p (v t) ∧ Cap α (v t).2.1
  anchor : ∀ t ∈ K, res (B t) (a t + u t) = 0 → v t = 0
  bound : ∀ t ∈ K, controlG (ref t) (tw δ n) (v t) d
  solves : ∀ t ∈ K, res (B t) (a t + (u t + v t)) = 0

end Nash

namespace Approx

open Nash
variable [Zoom] [Depth] [Early] [Slow] [Deep]
  {p : Hy ℕ} {α ρ : Hy ℝ} {K : Hy (Set Param)}
  {g ref : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
  {a u : Hy (Param → Pack)} (h : Approx p α ρ K g ref B a u)
include h

lemma funded : Funded (fund ρ) := by
  obtain ⟨l, u⟩ := ev_and.mp h.size
  constructor
  · unfold fund; ugrow [long_tick, l, r_pos]
  unfold fund; tempo [long_tick, l, u, r_pos]

section
variable {t : Hy Param} (ht : Ev (t ∈ K))
include ht

omit [Early] [Slow] [Deep] in
lemma loopsU : Ev (Loops p (u t)) := filter_all _ => ((¡h.loops) _ ¡ht).1

omit [Deep] in
lemma trial (n : ℕ) : Trial (ref t) α (tw r n) (u t) :=
  ⟨h.u_cont.slick ht, filter_all _ => ((¡h.loops) _ ¡ht).2,
    (h.prelim ht n).trans (by ugrow [r_pos, r_lt])⟩

lemma cue {j : ℕ} (hj : 1000 ≤ j) {n : Hy ℝ} (hn : Ev (long ≤ n)) {x : Hy Pack}
    (hx : Ev (InTune r j n (fund ρ) p α (ref t) (B t) (a t) (u t) x)) :
    Cue j n (fund ρ) p α (g t) (ref t) (B t) (a t) (u t) x :=
  ⟨h.ready ht, h.funded, hj, hn,
    fun q i => let ⟨n, c⟩ := q.higher i poly; (h.trial ht n).lose c,
    h.loopsU ht, hx⟩

lemma start {j : ℕ} (hj : 1000 ≤ j) :
    Ev (InTune r j long (fund ρ) p α (ref t) (B t) (a t) (u t) 0) := by
  let q := main hj (by ugrow [long_tick] : Ev (1 ≤ long))
  have b : Ev (0 ≤ fund ρ - fund ρ * long⁻¹) := by
    simp only [sub_nonneg]
    ugrow [long_tick, h.funded.pos]
  obtain ⟨e, he, c⟩ := q.force (h.error ht) (-100)
  have e' : Ev (e ≤ fund ρ * long^(-5000:ℝ)) := by
    unfold fund; ugrow [long_tick, c, (ev_and.mp h.size).1, r_pos]
  filter_upwards [b, he, e'] with _ b he e'
  exact ⟨.zero, control_valid.zero_of_nonneg b, by
    rw [add_zero]; exact force_valid.mono he e'⟩
end

variable [Cap.HighAPI] [CylAPI] [LayerAPI] [GravityAPI] [MacroAPI] [Adj.API]
  [Damping.EscapeAPI] [Gravity.API] [UpgradeAPI] [Cap.DZAPI] [Witness.API]

/-- Saturate finite-order conclusions; then apply the regularity and
density upgrades. -/
lemma final_of_each
    (he : ∀ j : ℕ, 1000 ≤ j → Ev (∃ v, Finish p α r (fund ρ) K ref B a u v j)) :
    ∃ v : Hy (Param → Pack), Corrects p α ρ K g ref B a u v := by
  obtain ⟨j, hj, hv⟩ := overspill
    (fun n => ∃ v, Finish p α r (fund ρ) K ref B a u v (max 1000 n))
    (fun _ => he _ (le_max_left ..))
  obtain ⟨v, hv⟩ := ev_exists.mp hv
  have high (n : ℕ) : Ev (n ≤ max 1000 j) :=
    (show Ev (n ≤ j) from hj (eventually_ge_atTop n)).mono fun e => e.trans (le_max_right ..)
  have cont : SlickOn K v :=
    fun n => filter_all _ => (¡hv).cont.lower ¡(high n)
  have cost {t : Hy Param} (ht : Ev (t ∈ K)) (n : ℕ) :
      Ev (controlG (ref t) (tw r n) (v t) (fund ρ)) :=
    filter_all _ =>
      (Weaker.of_tw (¡r_pos).le (Nat.cast_le.mpr ¡(high n))).control ((¡hv).bound _ ¡ht)
  refine ⟨v, cont, hv.mono (fun e => e.loops), hv.mono (fun e => e.anchor),
    fun ht n => ⟨_, cost ht n, by unfold fund; ugrow [long_tick]⟩, ?_⟩
  simp only [add_assoc]
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have tx (n : ℕ) : Trial (ref t) α (tw r n) (u t + v t) :=
    (h.trial ht n).add ⟨cont.slick ht, filter_all _ => ((¡hv).loops _ ¡ht).2,
      ⟨_, cost ht n, by ugrow [h.funded.small, r_pos, r_lt]⟩⟩
  have lx : Ev (Loops p (u t + v t)) :=
    filter_all _ => (¡(h.loopsU ht)).add ((¡hv).loops _ ¡ht).1
  have k := h.ready ht
  exact k.returns (by exact_mod_cast tx 303) lx
    (filter_all _ => (¡hv).solves _ ¡ht)
    (k.reachable lx ticket tx (by omega))

end Approx

namespace Nash

/-! ## Gauge arguments -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {P : Gauge E} (hp : P.Valid)
include hp

lemma patch {X : Type} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) {R : X → E → Prop}
    (hv : ∀ t ∈ K, Convex ℝ {x | R t x})
    (hl : ∀ t ∈ K, ∃ x, P.mem x ∧ (∀ᶠ s in 𝓝[K] t, R s x)) :
    ∃ f, GCont P K f ∧ ∀ t ∈ K, R t (f t) := by
  classical
  have := isCompact_iff_compactSpace.mp hK
  let S : K → Set hp.Space := fun t => {x | R t x.val}
  have h : ∀ t, Convex ℝ (S t) := fun t _ hx _ hy _ _ ha hb e => hv t t.2 hx hy ha hb e
  have l : ∀ t : K, ∃ x, ∀ᶠ s in 𝓝 t, x ∈ S s := by
    intro t
    obtain ⟨x, hx, h⟩ := hl t t.2
    rw [nhdsWithin_eq_map_subtype_coe t.2] at h
    exact ⟨⟨x, hx⟩, h⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const h l
  let f (t : X) := if h : t ∈ K then g ⟨t, h⟩ else 0
  have hc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict, domRestrict_dite]
    exact g.continuous
  refine ⟨_, fun t ht => GTends.space hp (hc t ht), ?_⟩
  intro t ht
  simp only [f, dite_eq_left ht]
  exact hg ⟨t, ht⟩

lemma mix {x y : E} {d : ℝ} (hx : P x d) (hy : P y d) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) : P (a • x + b • y) d := by
  have s := hp.add (hp.smul a hx) (hp.smul b hy)
  rwa [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, e, one_mul] at s

lemma eventually_nonzero {ι : Type} {l : Filter ι} {f : ι → E} {x : E}
    (s : P.Separated) (h : P.Tendsto f l x) (hn : x ≠ 0) :
    ∀ᶠ i in l, f i ≠ 0 := by
  obtain ⟨e, he, hx⟩ : ∃ e > 0, ¬ P x e := by
    by_contra! u
    exact hn (s (hp.closed u))
  filter_upwards [h e he] with i hi hz
  exact hx (by simpa only [hz, zero_sub, neg_neg] using hp.neg hi)

lemma tends_map {ι : Type} {l : Filter ι} {f : ι → E} {d : ι → ℝ}
    (hf : ∀ᶠ i in l, P (f i) (d i)) (hd : Tendsto d l (𝓝 0)) :
    P.Tendsto f l 0 := by
  intro ε he
  filter_upwards [hf, hd.eventually (gt_mem_nhds he)] with i h he
  rw [sub_zero]
  exact hp.mono h (le_of_lt he)

lemma limit_gcont {X : Type} [TopologicalSpace X] {K : Set X}
    {f : ℕ → X → E} (hc : ∀ i, GCont P K (f i))
    {d : ℕ → ℝ} (hstep : ∀ i, ∀ t ∈ K, P (f (i+1) t - f i t) (d i - d (i+1)))
    (hpos : ∀ i, 0 ≤ d i) (hd : Tendsto d atTop (𝓝 0))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {g : X → E} (hg : ∀ t ∈ K, GTends P (f · t) l (g t)) :
    GCont P K g := by
  have close (i : ℕ) (t : X) (ht : t ∈ K) : P (g t - f i t) (d i) := by
    have a := (hg t ht).sub hp (.const hp (hc i t ht).mem)
    apply hp.ball_of_tendsto a.tendsto
    filter_upwards [hl (eventually_ge_atTop i)] with j hj
    refine hp.mono (r := d i - d j) ?_ (sub_le_self _ (hpos _))
    induction j, hj using Nat.le_induction with
    | base => simp only [sub_self]; exact hp.zero
    | succ j hj ih =>
      rw [← sub_add_sub_cancel _ (f j t), ← sub_add_sub_cancel _ (d j), add_comm (d i - _)]
      exact hp.add (hstep j t ht) ih
  intro t ht
  refine ⟨(hg t ht).mem, fun ε he => ?_⟩
  obtain ⟨i, hi⟩ := (hd.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  change d i < ε/3 at hi
  filter_upwards [(hc i t ht).tendsto (ε/3) (by positivity), self_mem_nhdsWithin] with s hs hs'
  have v := hp.sub (hp.add (close i s hs') hs) (close i t ht)
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at v
  exact hp.mono v (by linarith only [hi])

end

section
variable {j p : ℕ} {α δ n d : ℝ}

/-! ## The local budgets -/

lemma convex_rate (ref : Tensor) {B : BlockField} (hb : IsCd 2 B) (t : Pack) :
    Convex ℝ {x | Rate δ j n d p α ref B t x} := by
  intro x hx y hy a b ha hb' e
  change Rate _ _ _ _ _ _ _ _ _ _ at hx hy
  have hx' := hx.toPart.smul a
  have hy' := hy.toPart.smul b
  refine ⟨hx'.add hy', ?_, mix control_valid hx.cost hy.cost ha hb' e, ?_⟩
  · intro h
    rw [hx.pin h, hy.pin h, smul_zero, smul_zero, add_zero]
  · rw [lin_add hb hx'.polished.canAdd hy'.polished.canAdd, lin_smul, lin_smul]
    have h := mix force_valid hx.linear hy.linear ha hb' e
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, e, one_smul] at h
    exact h

lemma Rate.persists {ι : Type} {l : Filter ι}
    {ref : Tensor} {B : BlockField} {t v : Pack}
    {ref' : ι → Tensor} {B' : ι → BlockField} {t' : ι → Pack}
    (h : Rate δ j n (d/2) p α ref B t v)
    (hn : 0 < n) (hd : 0 < d) (hs : Stable t.1)
    (hc : Persists (fun g => controlG g (scale δ j (nextScale n) 0)) ref (ceiling j+10))
    (hf : Persists (fun g => forceG g (scale δ j (nextScale n) (-100))) ref (ceiling j+10))
    (hr : GTends (cd (ceiling j+12)) ref' l ref)
    (hb : GTends (cd (ceiling j+12)) B' l B)
    (ht : GTends (cd (ceiling j+12)) t' l t) :
    ∀ᶠ i in l, Rate δ j n d p α (ref' i) (B' i) (t' i) v := by
  have hr := hr.lower (k := ceiling j+10) (by omega)
  have r := hb.res (n := ceiling j+10) ht hs
  have b := r.add cd_valid (hb.lin ht (.const cd_valid (h.polished _)) hs)
  have cheap (s : ℝ) : d/2*n^s < d*n^s :=
    mul_lt_mul_of_pos_right (half_lt_self hd) (by positivity)
  have pin : ∀ᶠ i in l, res (B' i) (t' i) = 0 → v = 0 := by
    by_cases e : res B t = 0
    · exact .of_forall fun _ _ => h.pin e
    · exact (eventually_nonzero cd_valid cd_sep r.tendsto e).mono fun _ h e => (h e).elim
  filter_upwards [hc hr (.const cd_valid (h.polished _)) h.cost (cheap _),
    hf hr b h.linear (cheap _), pin] with i ci bi pin
  exact ⟨h.toPart, pin, ci, bi⟩

end

/-! ## Internal criterion

The gates, proved open by the NSA argument below, let us take any
step; they also ensure stability (nondegeneracy) through
tight low control at the limit. -/

/-- High norm just for continuity. -/
abbrev top (j : ℕ) : ℕ := ceiling j + 12

/-- Gates for a step. -/
structure Door (δ : ℝ) (j : ℕ) (n d : ℝ) (p : ℕ) (α : ℝ)
    (ref : Tensor) (B : BlockField) (a u x : Pack) : Prop where
  stable : Stable (a+(u+x)).1
  cost : Persists (fun g => controlG g (scale δ j (nextScale n) 0)) ref (ceiling j+10)
  force : Persists (fun g => forceG g (scale δ j (nextScale n) (-100))) ref (ceiling j+10)
  play : ∃ v, Rate δ j n (d/2) p α ref B (a+(u+x)) v
  advance : ∀ v, Rate δ j n d p α ref B (a+(u+x)) v →
    InTune δ j (nextScale n) d p α ref B a u (x+v)

/-- Pointwise inputs. -/
structure Gates (δ : ℝ) (j : ℕ) (L d : ℝ) (p : ℕ) (α : ℝ)
    (ref : Tensor) (B : BlockField) (a u : Pack) : Prop where
  start : InTune δ j L d p α ref B a u 0
  stable : ∀ x, controlG ref (tw δ j) x d → Stable (a+(u+x)).1
  stamp : Drop (cd (j+6)) (controlG ref (tw δ j))
  readout : Drop (forceG ref (tw δ (j+100 : ℕ))) (cd 0)
  door : ∀ n, L ≤ n → ∀ x, InTune δ j n d p α ref B a u x →
    Door δ j n d p α ref B a u x

structure Script (δ : ℝ) (j : ℕ) (L d : ℝ) (p : ℕ) (α : ℝ) (K : Set Param)
    (ref : Param → Tensor) (B : Param → BlockField) (a u : Param → Pack) : Prop where
  start : 4 ≤ L
  d_pos : 0 < d
  p_pos : 0 < p
  delta : 0 ≤ δ
  compact : IsCompact K
  cont_ref : GCont (cd (top j)) K ref
  cont_B : GCont (cd (top j)) K B
  cont_a : GCont (cd (top j)) K a
  cont_u : GCont (cd (top j)) K u
  uniform : ∃ C > 0, ∀ g x b, controlG g (tw δ (j+100 : ℕ)) x b → cd (j+7) x (C*b)
  gates : ∀ t ∈ K, Gates δ j L d p α (ref t) (B t) (a t) (u t)

/-! ### Scale bookkeeping -/

lemma doubles {n : ℝ} (hn : 4 ≤ n) : 2*n ≤ nextScale n := by
  have hp : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have ht : (2 : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by norm_num; exact hn)
  rw [nextScale, show (1.5:ℝ) = 1/2+1 by norm_num, Real.rpow_add hp,
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right ht hp.le

lemma variance {d n : ℝ} (hd : 0 < d) (hn : 4 ≤ n) :
    d*n^(-4500:ℝ) ≤ 2*d*n⁻¹ - 2*d*(nextScale n)⁻¹ := by
  have ho : 1 ≤ n := (by norm_num : (1:ℝ) ≤ 4).trans hn
  have hp : 0 < n := zero_lt_one.trans_le ho
  have b : n^(-4500:ℝ) ≤ n⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ho (by norm_num)
  have a : 2*d*(nextScale n)⁻¹ ≤ d*n⁻¹ :=
    calc
      _ ≤ 2*d*(2*n)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (doubles hn)) (by positivity)
      _ = _ := by rw [mul_inv]; ring
  linarith only [a, mul_le_mul_of_nonneg_left b hd.le]

def turn (L : ℝ) : ℕ → ℝ
  | 0 => L
  | i+1 => nextScale (turn L i)

lemma climbs {L : ℝ} (hL : 4 ≤ L) (i : ℕ) : L + i ≤ turn L i := by
  induction i with
  | zero => simp [turn]
  | succ i ih =>
    have hb := doubles (show 4 ≤ turn L i by linarith only [hL, ih, Nat.cast_nonneg (α := ℝ) i])
    rw [turn, Nat.cast_succ]
    linarith only [hL, ih, hb, Nat.cast_nonneg (α := ℝ) i]

lemma tends {L : ℝ} (hL : 4 ≤ L) : Tendsto (turn L) atTop atTop :=
  tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 4).trans hL)).trans (climbs hL i))
    tendsto_natCast_atTop_atTop

lemma weaker {δ n : ℝ} (hd : 0 ≤ δ) (hn : 1 ≤ n) {j : ℕ}
    {i : ℝ} (hi : -100 ≤ i) :
    Weaker (tw δ (j+100 : ℕ)) (scale δ j n i) :=
  Weaker.to_tw hd hn (by positivity) (by push_cast; linarith only [hi])

/-! ### Repeated steps -/

lemma path_ex {X : Type} {P : ℕ → X → Prop} {R : ℕ → X → X → Prop}
    {x : X} (h : P 0 x) (s : ∀ i x, P i x → ∃ y, P (i+1) y ∧ R i x y) :
    ∃ f : ℕ → X, ∀ i, P i (f i) ∧ R i (f i) (f (i+1)) := by
  have a (i) (x : Subtype (P i)) : ∃ y : Subtype (P (i+1)), R i x y :=
    let ⟨y, hy, r⟩ := s i x x.2; ⟨⟨y, hy⟩, r⟩
  choose g r using a
  let f : ∀ i, Subtype (P i) := Nat.rec ⟨x, h⟩ g
  exact ⟨fun i => (f i).1, fun i => ⟨(f i).2, r i (f i)⟩⟩

namespace Script

variable {δ : ℝ} {j : ℕ} {L d : ℝ} {p : ℕ} {α : ℝ} {K : Set Param}
  {ref : Param → Tensor} {B : Param → BlockField} {a u : Param → Pack}
local notation "n" => turn L

structure Sound (_s : Script δ j L d p α K ref B a u) (i : ℕ) (x : Param → Pack) : Prop where
  cont : GCont (cd (top j)) K x
  tune : ∀ t ∈ K, InTune δ j (n i) d p α (ref t) (B t) (a t) (u t) (x t)
  pin : ∀ t ∈ K, res (B t) (a t + u t) = 0 → x t = 0

structure Song (s : Script δ j L d p α K ref B a u) (x : ℕ → Param → Pack) : Prop where
  sound : ∀ i, s.Sound i (x i)
  cost : ∀ i, ∀ t ∈ K, controlG (ref t) (tw δ (j+100 : ℕ))
    (x (i+1) t - x i t) (d * (n i)^(-4500:ℝ))

variable (s : Script δ j L d p α K ref B a u)
include s

lemma since (i : ℕ) : L ≤ n i :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (climbs s.start i)

lemma one (i : ℕ) : 1 ≤ n i := le_trans (by norm_num) (s.start.trans (s.since i))

lemma pos (i : ℕ) : 0 < n i := zero_lt_one.trans_le (s.one i)

lemma step (i) (x) (hx : s.Sound i x) :
    ∃ y, s.Sound (i+1) y ∧ ∀ t ∈ K, controlG (ref t) (tw δ (j+100 : ℕ))
      (y t - x t) (d * (n i)^(-4500:ℝ)) := by
  let z := fun t => a t + (u t + x t)
  have zc : GCont (cd (top j)) K z :=
    s.cont_a.add cd_valid (s.cont_u.add cd_valid hx.cont)
  have door (t) (ht : t ∈ K) :=
    (s.gates t ht).door (n i) (s.since i) (x t) (hx.tune t ht)
  obtain ⟨v, vc, hv⟩ : ∃ v, GCont (cd (top j)) K v ∧
      ∀ t ∈ K, Rate δ j (n i) d p α (ref t) (B t) (z t) (v t) := by
    refine patch cd_valid s.compact ?_ ?_
    · intro t ht
      exact convex_rate _ ((s.cont_B t ht).lower (show 2 ≤ top j by unfold top; omega)).isCd _
    · intro t ht
      have g := door t ht
      obtain ⟨v, hv⟩ := g.play
      exact ⟨v, hv.polished _, hv.persists (s.pos i) s.d_pos g.stable g.cost g.force
        (s.cont_ref t ht) (s.cont_B t ht) (zc t ht)⟩
  refine ⟨_, ⟨hx.cont.add cd_valid vc, fun t ht => ?_, ?_⟩, ?_⟩
  · rw [turn]
    exact (door t ht).advance _ (hv t ht)
  · intro t ht e
    have h := hx.pin t ht e
    rw [h, zero_add]
    exact (hv t ht).pin (by unfold z; rwa [h, add_zero])
  · intro t ht
    rw [add_sub_cancel_left]
    have hn := s.one (i+1)
    rw [turn] at hn
    exact (weaker s.delta hn (by norm_num)).control (hv t ht).cost

lemma concert : ∃ x, s.Song x := by
  have h : s.Sound 0 0 :=
    ⟨.zero cd_valid, by rw [turn]; exact fun t ht => (s.gates t ht).start, fun _ _ _ => rfl⟩
  obtain ⟨x, hx⟩ := path_ex h s.step
  exact ⟨x, fun i => (hx i).1, fun i => (hx i).2⟩

/-! ### Convergence -/

omit s in
lemma below : j+6 ≤ top j := by unfold top ceiling; omega

namespace Song

variable {s} {x} (h : s.Song x)
include h

lemma uniform_bound (i) (t) (ht : t ∈ K) :
    controlG (ref t) (tw δ (j+100 : ℕ)) (x i t) d :=
  (weaker s.delta (s.one i) (by norm_num)).control
    (control_valid.mono ((h.sound i).tune t ht).bound
      (sub_le_self _ (mul_nonneg s.d_pos.le (inv_nonneg.mpr (s.pos i).le))))

lemma cont {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {g : Param → Pack}
    (hg : ∀ t ∈ K, GTends (cd (j+6)) (x · t) l (g t)) :
    GCont (cd (j+6)) K g := by
  obtain ⟨C, hc, b⟩ := s.uniform
  have hd : Tendsto (fun i => C * (2*d*(n i)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using
      ((tends s.start).inv_tendsto_atTop.const_mul (2*d)).const_mul C
  refine limit_gcont cd_valid (fun i => (h.sound i).cont.lower below) ?_ ?_ hd hl hg
  · intro i t ht
    apply cd_lower (Nat.le_succ _)
    refine cd_valid.mono (b _ _ _ (h.cost i t ht)) ?_
    rw [← mul_sub, turn]
    exact mul_le_mul_of_nonneg_left (variance s.d_pos (s.start.trans (s.since i))) hc.le
  · intro i
    have := s.d_pos
    have := s.pos i
    positivity

section
variable {t} (ht : t ∈ K)
include ht

lemma point_limit (l : Ultrafilter ℕ) :
    ∃ v, Loops p v ∧ GTends (cd (j+6)) (x · t) l v := by
  obtain ⟨_, _, b⟩ := s.uniform
  exact extract_loops s.p_pos (.of_forall fun i => ((h.sound i).tune t ht).loops)
    (.of_forall fun i => b _ _ _ (h.uniform_bound i t ht))

variable {l : Filter ℕ} (hl : l ≤ atTop)

include hl in
lemma residual :
    (cd 0).Tendsto (fun i => res (B t) (a t + (u t + x i t))) l 0 := by
  have hd : Tendsto (fun i => d*(n i)^(-5000:ℝ)) l (𝓝 0) := by
    have y := (tendsto_rpow_neg_atTop (show (0:ℝ) < 5000 by norm_num)).comp (tends s.start)
    simpa only [mul_zero, Function.comp_apply] using (y.const_mul d).mono_left hl
  refine (s.gates t ht).readout.tendsto (tends_map force_valid (.of_forall fun i => ?_) hd)
  exact (weaker s.delta (s.one i) le_rfl).force ((h.sound i).tune t ht).residual

variable [l.NeBot] {v : Pack} (hv : GTends (cd (j+6)) (x · t) l v)
include hv

lemma cap : Cap α v.2.1 :=
  limit_cap hv.snd.fst (.of_forall fun i => ((h.sound i).tune t ht).cap)

lemma bound : controlG (ref t) (tw δ j) v d :=
  control_valid.ball_of_tendsto ((s.gates t ht).stamp.tendsto hv.tendsto)
    (.of_forall fun i =>
      (Weaker.of_tw s.delta (by push_cast; linarith)).control (h.uniform_bound i t ht))

lemma pin (e : res (B t) (a t + u t) = 0) : v = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ := (eventually_nonzero cd_valid cd_sep hv.tendsto hn).exists
  exact hi ((h.sound i).pin t ht e)

include hl in
lemma solves : res (B t) (a t + (u t + v)) = 0 := by
  have g (E : Type) [AddCommGroup E] [Module ℝ E] [CdScale E]
      {f : Param → E} (hf : GCont (cd (top j)) K f) :
      GTends (cd (0+2)) (fun _ => f t) l (f t) :=
    .const cd_valid (((hf t ht).lower below).lower (by omega)).mem
  have r := (g _ s.cont_B).res ((g _ s.cont_a).add cd_valid
      ((g _ s.cont_u).add cd_valid (hv.lower (by omega))))
    ((s.gates t ht).stable v (h.bound ht hv))
  exact sub_eq_zero.mp (cd_sep (cd_valid.tendsto_unique r.tendsto (h.residual ht hl)))

end

end Song

lemma finish : ∃ v, Finish p α δ d K ref B a u v j := by
  obtain ⟨x, h⟩ := s.concert
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose! v hv gt using (fun t (ht : t ∈ K) => h.point_limit ht l)
  exact ⟨v, (h.cont hl gt).lower (Nat.le_add_right ..),
    fun t ht => ⟨hv t ht, h.cap ht (gt t ht)⟩,
    fun t ht => h.pin ht (gt t ht),
    fun t ht => h.bound ht (gt t ht),
    fun t ht => h.solves ht hl (gt t ht)⟩

end Script

end Nash

/-! ## Opening the gates -/

open Nash

variable [Cap.HighAPI] [CylAPI] [LayerAPI] [GravityAPI] [MacroAPI] [Adj.API]

namespace Approx

variable [Zoom] [Depth] [Early] [Slow] [Deep]
  {p : Hy ℕ} {α ρ : Hy ℝ} {K : Hy (Set Param)}
  {g ref : Hy (Param → Tensor)} {B : Hy (Param → BlockField)}
  {a u : Hy (Param → Pack)} (h : Approx p α ρ K g ref B a u)
  {j : ℕ} (hj : 1000 ≤ j)
include h hj

lemma gates {t : Hy Param} (ht : Ev (t ∈ K)) :
    Ev (Gates r j long (fund ρ) p α (ref t) (B t) (a t) (u t)) := by
  have k := h.ready ht
  have stable : Ev (∀ x, controlG (ref t) (tw r j) x (fund ρ) →
      Stable (a t + (u t + x)).1) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have sum : u t + x ≲g[poly, controlG (ref t) (tw r j)] r ^ (1.79 : ℝ) :=
      control_ok.add (h.trial ht j).small ⟨_, hx, by ugrow [h.funded.small, r_pos, r_lt]⟩
    have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
    have wk : Ev (Weaker (tw r 2) (tw r j)) :=
      filter_all _ => Weaker.of_tw (¡r_pos).le hj'
    exact (k.signature_of_x (control_iff.mp
      (control_mono sum (Loses.of_weaker wk))).1).stable
  have door : Ev (∀ n, long ≤ n → ∀ x,
      InTune r j n (fund ρ) p α (ref t) (B t) (a t) (u t) x →
      Door r j n (fund ρ) p α (ref t) (B t) (a t) (u t) x) := by
    refine ev_forall.mpr fun n => ev_imp.mpr fun hn =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have cue := h.cue ht hj hn hx
    have advance : Ev (∀ v,
        Rate r j n (fund ρ) p α (ref t) (B t) (a t + (u t+x)) v →
        InTune r j (nextScale n) (fund ρ) p α (ref t) (B t) (a t) (u t) (x+v)) :=
      ev_forall.mpr fun _ => ev_imp.mpr cue.advance
    have cp := (crest (j := j) cue.one' le_rfl).persists_control k.metric
      (moderate_wt cue.one' _ _ _)
    have fp := (crest (j := j) cue.one' (i := -100) (by norm_num)).persists_force k.metric
      (moderate_wt cue.one' _ _ _)
    exact filter_all _ => ⟨¡cue.stable_now, ¡cp, ¡fp, ¡cue.play_rate, ¡advance⟩
  have stamp := (crest_tw (n := j) le_rfl).drop_control k.metric (moderate_tw _)
  have readout := (climb_tw (n := 0+6) (j := ↑(j+100 : ℕ)) (by push_cast; linarith)).drop_force
    k.metric (moderate_tw _)
  exact filter_all _ => ⟨¡(h.start ht hj), ¡stable, ¡stamp, ¡readout, ¡door⟩

lemma script :
    Ev (Script r j long (fund ρ) p α K ref B a u) := by
  have gates : Ev (∀ t ∈ K, Gates r j long (fund ρ) p α (ref t) (B t) (a t) (u t)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (h.gates hj)
  have uniform :=
    (climb_tw (n := j+7+6) (j := ↑(j+100 : ℕ)) (by push_cast; linarith)).uniform_control
  have start : Ev (4 ≤ long) := by ugrow [long_tick]
  exact filter_all _ =>
    ⟨¡start, ¡h.funded.pos, ¡h.ground.hp, (¡r_pos).le, ¡h.ground.compact,
      ¡(h.ref_cont (top j)), ¡(h.ground.b_cont (top j)),
      ¡(h.a_cont (top j)), ¡(h.u_cont (top j)), ¡uniform, ¡gates⟩

lemma fixedOrder : Ev (∃ v, Finish p α r (fund ρ) K ref B a u v j) :=
  filter_all _ => (¡(h.script hj)).finish

end Approx

public section

/-- Approximate-solution correction. -/
theorem makeCorrection [Damping.EscapeAPI] [Gravity.API] [UpgradeAPI] [Cap.DZAPI]
    [Witness.API] : CorrectionAPI where
  correct h := h.final_of_each fun _ => h.fixedOrder

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Solve.makeCorrection

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
