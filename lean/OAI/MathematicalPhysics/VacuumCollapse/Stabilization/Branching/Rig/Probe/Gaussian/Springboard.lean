module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Deck
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Proof of the probe theorem

Diagonally detected limiting symbol on the Deck, winning the finite
scatter tests. The axial gauge suppresses the trajectory-bending term,
while the primary term gives the claimed symbol on resonant pairs and
cancels off diagonal.

`makeProbe` combines both kinds of probes.

Context: Md3.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Set MeasureTheory

section
open scoped SmoothBranching.Ultra.Grow
variable [Zoom] [Depth] [Early] [Slow]

namespace Rapid

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {A B : Hy ℝ} {x : Hy E} {y : Hy F}

omit [Early] [Slow] in
lemma half {f : Hy (E × F → G)} (h : Rapid A f (x, y)) : Rapid A (fun y => f (x, y)) y := by
  have t : AllJetAt subp A (fun z => lens r f (x, y) (0, z)) 0 :=
    freeze_right (f := fun u z => lens r f (x, y) (u, z)) h
  simpa [lens, Rapid] using! t

omit [Early] [Slow] in
lemma ap {f : Hy (E → F →L[ℝ] G)} {g : Hy (E → F)} (h : Rapid A f x) (k : Rapid B g x) :
    Rapid (A * B) (fun y => f y (g y)) x := h.clm_apply k

variable {a b : Hy ℝ} {f : Hy (ℝ × E → F)}

lemma setIcc (d : b - a ≲[subp] 1) (h : ∀ s : Hy ℝ, Ev (s ∈ Icc a b) → Rapid A f (s, x)) :
    Rapid A (fun y => ∫ s in Icc a b, f (s, y)) x := by
  intro n
  let g : Hy (E → ℝ → F) := fun y s => f (s, x + r • y)
  refine (JetAt.setIntegral_compact' (μ := volume) (f := g) (K := Icc a b)
    (.of_forall (fun [_] => isCompact_Icc)) ?_ (fun s m => (h s m).half n)).mono ?_
  swap
  · simp only [Real.volume_real_Icc]
    have e : Ev (0 ≤ max (b - a) 0 ∧ max (b - a) 0 ≤ |b - a|) :=
      .of_forall ⟨le_max_right .., max_le (le_abs_self _) (abs_nonneg _)⟩
    ugrow [d, e]
  intro s m
  exact ((h s m).cd n).mono fun c => ContDiffAt.comp (f := fun p => (p.2, x + r • p.1))
    (g := f) (0, s) (by simpa) (by fun_prop)

lemma interval (d : b - a ≲[subp] 1) (h : ∀ s : Hy ℝ, Ev (s ∈ uIcc a b) → Rapid A f (s, x)) :
    Rapid A (fun y => ∫ s in a..b, f (s, y)) x := by
  have d' : a - b ≲[subp] 1 := by simpa using (show -(b - a) ≲[subp] 1 by ugrow [d])
  simp only [intervalIntegral, ← integral_Icc_eq_integral_Ioc]
  exact (setIcc d (fun s e => h s (e.mono (fun t => Icc_subset_uIcc t)))).sub
    (setIcc d' (fun s e => h s (e.mono fun t => by rw [uIcc_comm]; exact Icc_subset_uIcc t)))

end Rapid

namespace Deck

open Spring (State pos mom)
open Diapason

/-! ## Axial gauge -/

variable {d : Hy Deck} {q : Hy ℝ}

structure Pluck (d : Hy Deck) (f : Hy Fabric) : Prop extends Session d where
  rapid {q : Hy ℝ} : Mist q d.t → Rapid 1 (fun z => f (d.point z)) (d.center q)
  gauge {q : Hy ℝ} : Mist q d.t → Ev (∀ᶠ y in 𝓝 (d.path q), axial (d.north y) *ᵥ f y = 0)
  off {q : Hy ℝ} : Ev (q ∈ d.arc) → Ev (q ∉ d.Ring r) → Ev (f =ᶠ[𝓝 (d.path q)] 0)

namespace Play

variable [Flight.TrailTheory] {v : Hy Voice} {a : Hy Recording} (h : Play d v a)
include h

lemma gauge (m : Mist q d.t) : Ev
    (∀ᶠ y in 𝓝 (d.path q), cx (axial (d.north y)) *ᵥ concert d.s a y = 0) := by
  have z : Ev (∀ y, dist y (d.path q) < δₘ → cx (axial (d.north y)) *ᵥ a.u y = 0) :=
    ev_forall.mpr fun y => ev_imp.mpr fun k => by
      have r : Mist y (d.path q) := by
        have l : Ev (0 ≤ dist y (d.path q)) := .of_forall dist_nonneg
        unfold Mist; ugrow [k, l]
      have n := r.trans (h.on_path m)
      have e := n.of_nhds (by ustd [h.std]) (P := fun y => v.L y = d.north y)
        (by ustd [h.std, h.tape.std]) h.axis
      exact ((h.tape.axial n.tiny).and e).mono fun t => by rw [← t.2]; exact t.1
  filter_upwards [z, h.tape.clean (h.seen (h.in_arc m)), pitch.1] with _ z e p
  filter_upwards [e, Metric.ball_mem_nhds _ (Real.rpow_pos_of_pos p (0.4 : ℝ))] with y t l
  rw [concert, t, z y l]

lemma pluck_r : Pluck d (red (concert d.s a)) :=
  ⟨h.toSession, fun m => ((h.state m).fast (h.model m).jet).map realPart, fun m => (h.gauge m).mono
    (fun z => z.mono fun _ t => by rw [red, ← realPart_mulVec, t, map_zero]),
      fun w k => (h.off w k).mono red_dark⟩

lemma pluck_b : Pluck d (blue (concert d.s a)) :=
  ⟨h.toSession, fun m => ((h.state m).fast (h.model m).jet).map imagPart, fun m => (h.gauge m).mono
    (fun z => z.mono fun _ t => by rw [blue, ← imagPart_mulVec, t, map_zero]),
      fun w k => (h.off w k).mono blue_dark⟩

end Play

/-! ## Quadratic vanishing of Hamiltonian variation -/

section
variable (d : Deck)

def factor (z : State) := -(aff (d.g (pos z)) (mom z) / 2)

def squash (f : Fabric) (z : State) :=
  d.factor z • (back d.c f (pos z) *ᵥ d.spread z)

section
omit [Zoom] [Depth] [Early] [Slow]

lemma center_spread (q : ℝ) : d.spread (d.center q) = 0 := sub_self _

lemma center_squash (f) (q : ℝ) : d.squash f (d.center q) = 0 := by simp [squash, center_spread]

lemma quad (f : Fabric) (z : State) (e : axial (d.north (d.point z)) *ᵥ f (d.point z) = 0) :
    Spring.charge d.g (back d.c f) z = dotProductB (d.spread z) (d.squash f z) := by
  rw [d.axis, pole, axial_mulVec, show pos z 0 = z.1 from rfl] at e
  let H := back d.c f (pos z)
  have a : H *ᵥ d.along z.1 = 0 := by
    show pull (mat (f (d.point z))) _ *ᵥ _ = 0
    rw [pull_mulVec, e, mulVec_zero]
  have b (v) : bil H v (d.along z.1) = 0 := by rw [bil, a, dotProduct_zero]
  rw [squash, dotProductB_apply, dotProduct_smul, smul_eq_mul]
  show _ = _ * bil H _ _
  rw [spread, bil_sub_right, b, sub_zero, bil_sub_left,
    bil_comm (show H.IsSymm from Diapason.symm ..) (d.along z.1), b, sub_zero]; rfl
end

end

namespace Session

variable (h : Session d)
include h

lemma factor : Dew d.z₀ d.factor :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => (h.staff n).mono fun a =>
    ((((cd_aff a.start.1.sliced a.start.2).comp d.z₀
      (a.ge.contDiffAt.prodMk mom.contDiff.contDiffAt)).div_const _).neg)

lemma digest : Dew d.z₀ (fun z => decode d.c (pos z)) :=
  .smooth (by ustd [h.std]) (by ustd [h.std])
    (.of_forall ((decode_cd _).comp pos.contDiff).contDiffAt)

lemma quick_spread (m : Mist q d.t) : Rapid r d.spread (d.center q) :=
  Rapid.small (h.spread (h.center m)) (.of_forall (d.center_spread q))

end Session

namespace Pluck

variable {f g : Hy Fabric} (h : Pluck d f)
include h

lemma vary (m : Mist q d.t) : Rapid 1 (fun z => back d.c f (pos z)) (d.center q) :=
  (Rapid.ap (lens_jet (h.digest (h.center m))) (h.rapid m)).mono (by ugrow [])

lemma squash (m : Mist q d.t) : Rapid r (d.squash f) (d.center q) :=
  ((lens_jet (h.factor (h.center m))).smul
    (((h.vary m).map mulVecB).clm_apply (h.quick_spread m))).mono (by ugrow [])

omit [Early] [Slow] in
lemma quad (m : Mist q d.t) : Ev (Spring.charge d.g
    (back d.c f) =ᶠ[𝓝 (d.center q)] fun z => dotProductB (d.spread z) (d.squash f z)) :=
  (h.gauge m).mono fun e =>
    ((d.point_cd.continuous.tendsto _).eventually e).mono fun z => d.quad f z

lemma rest (m : Mist q d.t) : Ev (d.jump f (d.center q) = 0) := by
  filter_upwards [h.quad m, (h.quick_spread m).cd 1, (h.squash m).cd 1] with _ e a b
  rw [jump, Spring.jump, e.fderiv_eq, (dotProductB.hasFDerivAt_of_bilinear (a.differentiableAt
    (by decide)).hasFDerivAt (b.differentiableAt (by decide)).hasFDerivAt).fderiv,
      center_spread, center_squash]
  simp

lemma still : Ev (∀ q ∈ d.arc, d.jump f (d.center q) = 0) :=
  ev_forall.mpr fun q => ev_imp.mpr fun w => by
    by_cases m : Ev (q ∈ d.Ring r)
    · exact h.rest (ring_mist m)
    · exact (h.off w (ev_not.mpr m)).mono jump_zero

lemma small (m : Mist q d.t) : Rapid r (d.jump f) (d.center q) :=
  let a : Rapid (r * r) (Spring.charge d.g (back d.c f)) (d.center q) := Rapid.germ
    (((h.quick_spread m).map dotProductB).clm_apply (h.squash m)) (h.quad m)
  (a.fd.map Spring.lift).mono (by ugrow [pitch])

end Pluck

/-! ## Bending -/

def float (d : Deck) (f : Fabric) (q : ℝ) (z : State) := d.slide z q (d.jump f z)

namespace Pluck

variable {f g : Hy Fabric} (h : Pluck d f)
include h

lemma small_float (m : Mist q d.t) {b : Hy ℝ}
    (t : AllJetAt subp 1 (Function.uncurry d.slide) (d.center q, b)) :
    Rapid r (d.float f b) (d.center q) :=
  let a : Rapid 1 (fun z => d.slide z b) (d.center q) := lens_jet (fun n => (t n).partial_left)
  (a.ap (h.small m)).mono (by ugrow [])

lemma push (m : Mist q d.t) : Rapid 1
    (fun x => fderiv ℝ (d.R.carry (d.jump f) q d.R.b) (d.R.atTime q x)) d.e := by
  have t : Rapid r (d.R.carry (d.jump f) q d.R.b) (d.R.atTime q d.e) :=
    (h.small_float m (h.walk ((h.center m).pair .refl))).half
  exact (t.fd.pre (h.run_x m).snd).mono (by ugrow [pitch])

lemma drift (m : Mist q d.t) {s : Hy ℝ} (w : Ev (s ∈ d.arc)) :
    Rapid r (fun z : State => d.float f q (d.run z.1 z.2)) (s, d.e) := by
  by_cases n : Ev (s ∈ d.Ring r)
  · exact (h.small_float (ring_mist n) (h.slide ((h.center (ring_mist n)).pair m))).pre
      (f := Function.uncurry d.run) (x := (s, d.e)) (h.run ((ring_mist n).pair .refl))
  refine Rapid.black ?_
  filter_upwards [h.off w (ev_not.mpr n), w, h.staff 0] with _ k w t
  filter_upwards [((d.point_cd.continuous.tendsto _).comp (t.run w).continuousAt).eventually
    k.eventually_nhds] with z e
  rw [float, jump_zero (z := d.run z.1 z.2) e, map_zero]; rfl

lemma integral (m : Mist q d.t) :
    Rapid r (fun x => d.R.integrate (d.jump f) x q) d.e :=
  Rapid.interval (a := d.a) (b := q) (by
    have t : d.t - d.a ≲[subp] 1 := cheap (by ustd [h.std])
    rw [show (fun [UIdx] => q - d.a) = (fun [UIdx] => q - d.t + (d.t - d.a)) by simp]
    have u : |q - d.t| ≲[subp] δₘ := by simpa using m.sub
    ugrow [t, u, pitch]) (fun s w => h.drift m
      ((w.and (h.in_arc m)).mono fun t => uIcc_subset_uIcc left_mem_uIcc t.2 t.1))

lemma bend (k : Pluck d g) (m : Mist q d.t) : Rapid r (d.bend f g q) d.e :=
  (((lens_jet h.out.here).map tautB).clm_apply ((h.push m).ap (k.integral m))).mono (by ugrow [])

lemma both (k : Pluck d g) (m : Mist q d.t) : Rapid r (d.bendBoth f g q) d.e :=
  (h.bend k m).add (k.bend h m)

end Pluck

variable [Flight.TrailTheory]

lemma Play.stroke {v : Hy Voice} {a : Hy Recording} (h : Play d v a) (n) :
    Ev (d.StrokeC n (concert d.s a)) := by
  filter_upwards [h.tape.usable.cd 2, h.tape.usable.project realPart n, h.tape.usable.project
    imagPart n, h.pluck_r.still, h.pluck_b.still] with _ c u v z y using ⟨c, ⟨u.1, z⟩, v.1, y⟩

namespace Live

variable {p : Hy KeyPair} (h : Live d p)
include h

lemma bend (m : Mist q d.t) : Rapid r (d.bendPair (d.piece p) q) d.e :=
  (h.left.pluck_r.both h.right.pluck_r m).sub (h.left.pluck_b.both h.right.pluck_b m)

lemma relay {j n} (l : j + 8 ≤ n) : Ev
    (RelaySum d.a d.b (d.measured n j p) (d.feed j r (d.piece p))) := by
  filter_upwards [h.cast l, h.left.stroke n, h.right.stroke n, h.duet.usable.cd 2,
    h.duet.usable.project realPart n, pitch.1] with _ a b c e k t
  exact Score.reads (m := d.piece p) ⟨a, b, c, k.1, e⟩ t.ne'

end Live
end Deck

/-! ## Primary glint -/

local notation "Ω" => Fin 2 → ℂ
local notation "CJ" => Jet2 (Ten ℂ)
local notation "J" => Jet2 (Ten ℝ)

def spark (t : Tone) : CJ := flash t.1 t.2

open Carrier

namespace Model
open scoped BJ

variable {x : Hy (V 4)} {φ : Hy PhaseFun} {a u : Hy CField} (h : Model x φ a u)
include h

lemma foil_diff : Mist (foil r φ a x) (foil 0 φ a x) := by
  have s := Scale.one h.mem
  suffices g : Grade 1 δₘ (fun y => foil r φ a y - foil 0 φ a y) x from .of_sub g.val
  simp [foil]
  refine Grade.prodMk (Grade.prodMk ?_ (Grade.pi fun i => ?_))
    (Grade.pi fun i => Grade.pi fun j => ?_)
  · bjet []
  · simp; bjet [h.amp.D s i, pitch]
  · simp only [Pi.sub_apply, add_assoc, add_sub_cancel_left]
    bjet [h.amp.D s i, h.amp.D s j, h.slow.D s i, h.slow.D s j,
      h.slow.D2 s i j, h.amp, h.amp.D2 s i j, pitch]

lemma sparkle {t : Hy Tone} (s : Std 2 t) (e : Ev (zeta φ x = cv t.1)) (m : Mist (a x) t.2) :
    Mist (foil r φ a x) (spark t) := by
  have k : Dew t.2 (flash t.1) := .smooth (by ustd [s]) (by ustd [s])
    (.of_forall (by unfold flash; fun_prop))
  refine h.foil_diff.trans (Mist.trans (.of_eq ?_) (k.mist m))
  filter_upwards [e] with _ e
  simp [foil, flash, show ∀ i, D i φ x = t.1 i from congrFun e]

end Model

lemma pitch_mist : Mist r 0 :=
  by unfold Mist; rw [show (fun [UIdx] => dist r 0) = (fun [UIdx] => |r|) by simp]; ugrow [pitch]

namespace Deck

open Spring (State pos mom)
open Diapason

variable {d : Hy Deck} {q : Hy ℝ}

namespace Session

variable (h : Session d)
include h

lemma backdrop : Dew ((0 : ℝ), d.s.x) (fun z => snap z.1 d.s.g z.2) :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    ((h.staff n).and h.lab.openScene.mem).mono fun t =>
      (cd_scale.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp (0, d.s.x)
        (contDiffAt_fst.prodMk ((rj2_cd t.2 (t.1.cd.contDiffAt t.2)
          (by push_cast; gcongr; decide)).comp (f := Prod.snd) ((0 : ℝ), d.s.x) contDiffAt_snd))

omit h [Zoom] [Depth] [Early] [Slow] in
lemma plain : Ev (snap 0 d.s.g d.s.x = Mean.flat d.bell.m) :=
  .of_forall (by intro; simp [snap, scaleJet2, scaleJet1]; rfl)

lemma snap_mist : Mist (snap r d.s.g d.s.x) (Mean.flat d.bell.m) :=
  (h.backdrop.mist (pitch_mist.pair .refl)).trans (.of_eq plain)

lemma key_dew : Dew ((0 : ℝ), d.z₀) (Function.uncurry d.key) := by
  refine .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => ?_
  filter_upwards [h.ok, (h.backdrop.here n).1, (h.tail.here n).1, (h.point.here n).1] with _ a b c p
  rw [← a.base] at b
  let z := ((0 : ℝ), d.z₀)
  have s := b.comp (f := fun x => (x.1, d.point x.2)) z
    (contDiffAt_fst.prodMk (p.comp (f := Prod.snd) z contDiffAt_snd))
  refine ((chord_cd ?_ a.ready.left.start).of_le (WithTop.coe_le_coe.mpr le_top)).comp z
    ((((pos.contDiff.comp contDiff_snd).contDiffAt).prodMk
      ((mom.contDiff.comp contDiff_snd).contDiffAt.prodMk
        ((c.comp (f := Prod.snd) z contDiffAt_snd).prodMk contDiffAt_fst))).prodMk s)
  exact a.start.1.sliced

lemma key_image (m : Mist q d.t) :
    Mirror (lens r (fun x => d.key r (d.run q x)) d.e) (fun _ => d.bell.base) := by
  have z := pitch_mist.pair (h.center m)
  refine Mirror.freeze ((h.run_x m).comp_left (freeze_right (h.key_dew z)))
    ((h.key_dew.mist z).trans (.of_eq ?_))
  filter_upwards [h.base, plain (d := d)] with _ e k
  show d.key 0 d.z₀ = _
  rw [key, e, k]; rfl

end Session

def gleam (d : Deck) (r q : ℝ) (v : Voice) (a : Recording) :=
  lineWave (cis r (d.ink a.φ q)) (stamp (sp (d.bell.note v)))

variable [Flight.TrailTheory]

namespace Play

variable {v : Hy Voice} {a : Hy Recording} (h : Play d v a)
include h

lemma diff : Ev (DifferentiableAt ℝ a.φ d.s.x) := h.angle.mono (·.diff)

lemma note : Ev (zeta a.φ d.s.x = cv (d.bell.sound v).1) :=
  h.tape.phase_event.mono fun e => funext fun i => by
    show rad d.s.x • pd i a.φ d.s.x = (↑(rad d.s.x * pitchCov d.s v i) : ℂ)
    rw [e.2, Complex.real_smul, Complex.ofReal_mul]

lemma sparkle : Mist (foil r a.φ a.A d.s.x) (spark (d.bell.sound v)) :=
  (h.tape.model (Mist.width .refl)).sparkle (by ustd [h.std, h.tape.std]) h.note
    (.of_sub (h.tape.played.amp.event.trans (by ugrow [pitch])))

lemma shine (m : Mist q d.t) :
    Mirror (lens r (fun x => snap r (concert d.s a) (d.cut q x)) d.e)
      (fun y => d.gleam r q v a y • spark (d.bell.sound v)) :=
  h.melody.snapshot h.model h.sparkle m

end Play

def peal (d : Deck) (v w : Voice) : Tone :=
  let k := (d.bell.sound v).1 + (d.bell.sound w).1
  (k, knock d.bell.m (d.bell.sound v) (d.bell.sound w) k)

def clang (d : Deck) (v w : Voice) (z : J × CJ × CJ) :=
  invert d.bell.m (cv (d.peal v w).1) *ᵥ polarize (eh z.1) z.2.1 z.2.2

def anvils (d : Deck) (v w : Voice) :=
  (Mean.flat d.bell.m, spark (d.bell.sound v), spark (d.bell.sound w))

omit [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory] in
lemma clang_cd (d : Deck) (v w) (t : (mat d.bell.m).det ≠ 0) :
    ContDiffAt ℝ ∞ (d.clang v w) (d.anvils v w) := by
  have c : ContDiffAt ℝ ∞ (fun z => eh z.1) (d.anvils v w) :=
    (eh_cd (z := (d.anvils v w).1) t _).comp (f := Prod.fst) (d.anvils v w) contDiffAt_fst
  have u : ContDiffAt ℝ ∞ (fun z => z.2.1) (d.anvils v w) := contDiffAt_snd.fst
  have l : ContDiffAt ℝ ∞ (fun z => z.2.2) (d.anvils v w) := contDiffAt_snd.snd
  have a := c.clm_apply (reJ.contDiff.contDiffAt.comp _ u)
  have b := c.clm_apply (imJ.contDiff.contDiffAt.comp _ u)
  have r := reJ.contDiff.contDiffAt.comp _ l
  have i := imJ.contDiff.contDiffAt.comp _ l
  let L := ((invert d.bell.m (cv (d.peal v w).1)).mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp _ ((packC : Ten ℝ × Ten ℝ →L[ℝ] Ten ℂ).contDiff.contDiffAt.comp _
    (((a.clm_apply r).sub (b.clm_apply i)).prodMk ((b.clm_apply r).add (a.clm_apply i))))

variable {p : Hy KeyPair}

namespace Live

variable (h : Live d p)
include h

lemma note : Ev (zeta p.phase d.s.x = cv (d.peal p.v p.w).1) := by
  filter_upwards [h.left.note, h.right.note, h.left.diff, h.right.diff] with _ a b c e
  rw [peal, cv_add, ← a, ← b]
  exact funext fun _ => D_add c e

omit [Flight.TrailTheory] in
lemma clang_dew : Dew (d.anvils p.v p.w) (d.clang p.v p.w) :=
  .smooth (by ustd [h.std, h.left.tape.std, h.right.tape.std])
    (by ustd [h.std, h.left.tape.std, h.right.tape.std])
    ((h.gd.and h.left.tape.mem).mono fun t => clang_cd _ _ _ (t.1 _ t.2).det_ne)

lemma amplitude : Mist (overtone r d.s p.a p.b d.s.x) (d.peal p.v p.w).2 := by
  refine (Mist.of_eq ?_).trans
    (h.clang_dew.mist (h.snap_mist.pair (h.left.sparkle.pair h.right.sparkle)))
  filter_upwards [h.left.note, h.right.note, h.left.diff, h.right.diff] with _ a b c e
  rw [overtone, beatAmp, zeta_sum c e, a, b, realPart_cv, realPart_cv]; rfl

lemma sparkle : Mist (foil r p.phase (overtone r d.s p.a p.b) d.s.x) (spark (d.peal p.v p.w)) :=
  (h.release.model h.left.tape.event (Mist.width .refl)).sparkle
    (by ustd [h.std, h.left.tape.std, h.right.tape.std]) h.note h.amplitude

end Live

def glow (d : Deck) (p : KeyPair) (r q : ℝ) := cis r (d.ink p.phase q)

def glint (d : Deck) (p : KeyPair) (r q : ℝ) := lineWave (d.glow p r q) (stamp (d.pitch3 p))

omit [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory] in
lemma glint_eq (d : Deck) (p : KeyPair) (r q : ℝ) (y) :
    d.glint p r q y = d.gleam r q p.v p.a y * d.gleam r q p.w p.b y := by
  have e (u v) : stamp (u + v) y = stamp u y + stamp v y := by
    show Complex.ofReal ((u + v) ⬝ᵥ y.1) = _
    rw [add_dotProduct, Complex.ofReal_add]; rfl
  simp only [glint, glow, pitch3, gleam, lineWave, ink, KeyPair.phase, Pi.add_apply,
    cis_add, sp_add, e, mul_add, Complex.exp_add]
  rw [mul_mul_mul_comm]

omit [Flight.TrailTheory] in
lemma both_mirror {k l : Hy (Phase → Pairing)} (t : Mirror k l)
    {a b c u v w : Hy (Phase → CJ)} (e : Mirror a u) (f : Mirror b v) (g : Mirror c w) :
    Mirror (fun y => bothNotes (k y) (a y) (b y) (c y))
      (fun y => bothNotes (l y) (u y) (v y) (w y)) := by
  have p := t.map (ContinuousLinearMap.fst ..)
  have q := t.map (ContinuousLinearMap.snd ..)
  have r := q.ap (e.map reJ)
  have i := q.ap (e.map imJ)
  have h := f.map reJ
  have z := f.map imJ
  let L := (packC : V 2 × V 2 →L[ℝ] (Ω))
  exact (((p.ap (g.map reJ)).prod (p.ap (g.map imJ))).map L).add
    ((((r.ap h).sub (i.ap z)).prod ((i.ap h).add (r.ap z))).map L)

namespace Live

variable (h : Live d p)
include h

lemma shine (m : Mist q d.t) :
    Mirror (lens r (fun x => snap r p.c.w (d.cut q x)) d.e)
      (fun y => d.glint p r q y • spark (d.peal p.v p.w)) :=
  h.melody.snapshot h.model h.sparkle m

lemma primary (m : Mist q d.t) :
    Mirror (lens r (fun x => d.primary r (d.piece p) (d.run q x)) d.e)
      (fun y => d.glint p r q y • d.hit p) :=
  (both_mirror (h.key_image m) (h.left.shine m) (h.right.shine m) (h.shine m)).image_eq
    (.of_forall (funext fun y => by rw [glint_eq, both_smul]; rfl))

lemma keyhole (m : Mist q d.t) (i) :
    Mirror (lens r (fun x => (d.primary r (d.piece p) (d.run q x) i).re) d.e)
      (fun y => (d.glint p r q y * d.hit p i).re) :=
  (h.primary m).map (Complex.reCLM.comp (ContinuousLinearMap.proj i))

lemma current (m : Mist q d.t) :
    Mirror (lens r (d.current r (d.piece p) q) d.e) (fun y => (d.glint p r q y * d.hit p 0).re) :=
  (h.keyhole m 0).plus ((h.bend m).mono (by ugrow [pitch]))

end Live

/-! ## Feed approximation -/

omit [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory] in
lemma tap_glint (j : ℕ) (v : V 3) (u : Ω) (c : ℂ) (t : Tap Phase j) :
    (flare j v (c • u)).1 t = if t.ord = j then tap t.letters
      (fun y => (lineWave c (stamp v) y * u 0).re) 0 else 0 := by
  simp only [flare, Pi.smul_apply, pattern]
  split
  next e =>
    let L := Complex.I • stamp v
    let f y := (c * u 0) * Complex.exp (L y)
    have a : (fun y => (lineWave c (stamp v) y * u 0).re) = fun y => Complex.reCLM (f y) :=
      funext fun y => congrArg Complex.re (mul_right_comm ..)
    rw [a, tap_map _ (by unfold f; fun_prop)]
    unfold f
    rw [tap_exp]
    have b (y) : L y = Complex.I * Complex.ofReal (v ⬝ᵥ y.1) := rfl
    simp only [b, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Complex.ofReal_prod, Complex.reCLM_apply]
    rw [← mul_assoc, mul_comm (c * u 0), Complex.re_mul_ofReal,
      show Complex.I ^ t.ord = Complex.I ^ j from congrArg _ e]; rfl
  · exact smul_zero _

def coronaL (j : ℕ) (v : V 3) : (Ω) →L[ℝ] Slot j := LinearMap.toContinuousLinearMap
  { toFun := flare j v
    map_add' := by intro; by_cases k : j = 1 <;> simp [flare, mul_add, add_smul, k]
    map_smul' := by
      intro c u
      simp only [flare, Pi.smul_apply, mul_left_comm (Complex.I ^ j) (c : ℂ), Complex.real_smul,
        Complex.re_ofReal_mul, mul_smul, RingHom.id_apply, Prod.smul_mk]
      split
      · rfl
      · rw [smul_zero] }

def corona (j : ℕ) (v : V 3) (u : Ω) : ℂ →L[ℝ] Slot j :=
  (coronaL j v).comp (((ContinuousLinearMap.lsmul ℂ ℂ).flip u).restrictScalars ℝ)

def glimmer (d : Deck) (j : ℕ) (p : KeyPair) := corona j (d.pitch3 p) (d.hit p)

omit [Zoom] [Depth] [Early] [Slow] [Flight.TrailTheory] in
lemma glimmer_one (d : Deck) (j) (p) : d.glimmer j p 1 = d.sound p j := by
  show flare _ _ ((1 : ℂ) • d.hit p) = _
  rw [one_smul]; rfl

namespace Live

variable (h : Live d p)
include h

omit [Early] [Slow] [Flight.TrailTheory] in
lemma standard (j : ℕ) : Std 2 (d.glimmer j p) := by
  unfold glimmer; ustd [h.pitch_std, h.hit_std]

/-- Instantaneous estimate: after scaling, `feed` close to the predicted
slot flash, with the carrier at this time (`glow`) multiplying in. -/
lemma flash (j : ℕ) (m : Mist q d.t) :
    Mist (r ^ j • d.feed j r (d.piece p) q) (d.glimmer j p (d.glow p r q)) := by
  change Mist _ (flare _ _ (d.glow p r q • d.hit p))
  refine Mist.pair (Mist.pi (fun t => ?_)) ?_
  · change Mist _ ((flare j (d.pitch3 p) (d.glow p r q • d.hit p)).1 t)
    simp_rw [tap_glint]
    exact scale_tap (by ugrow [pitch]) (h.current m).image (h.current m).err _ t.le
  · simp only [feed, Pi.smul_apply]
    cases j with
    | zero => simp; exact .refl
    | succ j =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.succ.injEq, smul_eq_mul]
      have t := scale_tap (by ugrow [pitch]) (h.keyhole m 1).image
        (h.keyhole m 1).err 0 (Nat.zero_le j)
      simp only [glint, lineWave, tap_zero, map_zero, mul_zero, Complex.exp_zero, mul_one] at t
      simp only [eq_comm (a := j)]
      refine (Mist.of_eq ?_).trans t
      filter_upwards [pitch.1] with _ a
      rw [pow_succ, mul_assoc, mul_inv_cancel_left₀ a.ne']; rfl

end Live
end Deck

/-! ## Through the slit -/

namespace Deck

def lower (d : Deck) (r : ℝ) := d.t - r ^ (0.4 : ℝ)

def upper (d : Deck) (r : ℝ) := d.t + r ^ (0.4 : ℝ)

def polarity (d : Deck) : ℝ := if d.a ≤ d.b then 1 else -1

variable {d : Hy Deck} {q : Hy ℝ}

lemma rising : Ev (d.lower r ≤ d.upper r) :=
  pitch.1.mono fun p =>
    le_trans (sub_le_self _ (by positivity)) (le_add_of_nonneg_right (by positivity))

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {v w : Hy E} {f g : Hy (ℝ → E)}

def collect (d : Deck) (r : ℝ) (f : ℝ → E) := ∫ q in d.lower r..d.upper r, f q

def Tray (d : Hy Deck) (v : Hy E) (f : Hy (ℝ → E)) := Ev (RelaySum (d.lower r) (d.upper r) v f)

namespace Tray

lemma of_cont (h : Ev (ContinuousOn f (d.Ring r))) : Tray d (d.collect r f) f :=
  (h.and rising).mono fun t => ⟨by rw [uIcc_of_le t.2]; exact t.1, rfl⟩

omit [Early] [Slow] in
lemma map [CompleteSpace E] [CompleteSpace F] (t : Tray d v f) (L : Hy (E →L[ℝ] F)) :
    Tray d (L v) (fun q => L (f q)) :=
  Ev.mono t (fun a => ⟨L.continuous.comp_continuousOn a.cont,
    (congrArg L a.eq).trans (L.intervalIntegral_comp_comm a.integral).symm⟩)

omit [Early] [Slow] in
lemma sub (t : Tray d v f) (s : Tray d w g) : Tray d (v - w) (fun q => f q - g q) :=
  (ev_and.mpr ⟨t, s⟩).mono fun m => m.1.sub m.2

lemma bound (t : Tray d v f) {B : Hy ℝ} (b : ∀ q : Hy ℝ, Ev (q ∈ d.Ring r) → ‖f q‖ ≲[subp] B) :
    ‖v‖ ≲[subp] B * δₘ := by
  have z : Ev (∃ q ∈ d.Ring r, 0 ≤ ‖v‖ ∧ ‖v‖ ≤ ‖f q‖ * (2 * δₘ)) := by
    filter_upwards [t, rising (d := d)] with _ a p
    obtain ⟨q, u, k⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc a.cont.norm
    rw [uIcc_of_le p] at u
    refine ⟨q, u, norm_nonneg _, ?_⟩
    rw [a.eq, show 2 * δₘ = |d.upper r - d.lower r| by
      rw [abs_of_nonneg (sub_nonneg.mpr p)]; unfold upper lower; ring]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ h => k (uIoc_subset_uIcc h)
  obtain ⟨q, m⟩ := ev_exists.mp z
  ugrow [m.right, b q m.left]

lemma slit (h : Session d) (t : Ev (RelaySum d.a d.b v f))
    (e : ∀ q : Hy ℝ, Ev (q ∈ d.arc) → Ev (q ∉ d.Ring r) → Ev (f q = 0)) :
    Tray d (d.polarity • v) f := by
  have s : Ev (∀ q ∈ d.Ring r, q ∈ d.arc) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun m => h.in_arc (ring_mist m)
  have z : Ev (∀ q ∈ d.arc \ d.Ring r, f q = 0) := ev_forall.mpr fun _ => ev_imp.mpr fun w => e _
    (w.mono (·.1)) (w.mono (·.2))
  unfold Tray
  filter_upwards [t, s, z, rising (d := d)] with _ a s z p
  refine ⟨by rw [uIcc_of_le p]; exact a.cont.mono (fun _ => s _), ?_⟩
  rw [a.eq, intervalIntegral.integral_of_le p, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := Icc (d.lower r) (d.upper r)) measurableSet_uIcc (fun _ => s _) z, polarity]
  split
  next l => rw [one_smul, uIcc_of_le l, intervalIntegral.integral_of_le l,
    integral_Icc_eq_integral_Ioc]
  next l => rw [neg_one_smul, uIcc_of_ge (not_le.mp l).le,
    intervalIntegral.integral_of_ge (not_le.mp l).le, neg_neg, integral_Icc_eq_integral_Ioc]

end Tray

omit [Depth] [Slow] in
lemma post_std {x : Hy E} {A : Hy ℝ} (a : ‖x‖ ≲[subp] A) {L : Hy (E →L[ℝ] F)} (s : Std 2 L) :
    ‖L x‖ ≲[subp] A := by
  have e : Ev (0 ≤ ‖L x‖ ∧ ‖L x‖ ≤ ‖L‖ * ‖x‖) := .of_forall ⟨norm_nonneg _, L.le_opNorm _⟩
  have t : ‖L‖ ≲[subp] 1 := cheap (by ustd [s])
  ugrow [t, e, a]

end
end Deck

namespace Dew

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {x y : Hy ℝ} {f : Hy (ℝ → E)} (h : Dew x f)
include h

omit [Early] [Slow]

lemma der : Dew x (deriv f) := fun _ m =>
  (h.fd m).map (ContinuousLinearMap.apply ℝ E (1 : ℝ))

lemma diff (m : Mist y x) : Ev (DifferentiableAt ℝ f y) :=
  (h m 1).1.mono fun a => a.differentiableAt (by decide)

variable (L : E →L[ℝ] F)

lemma step (e : Ev (L (f x) = 0)) (m : Mist y x) {A : Hy ℝ}
    (b : ∀ z : Hy ℝ, Mist z x → dist z x ≲[subp] dist y x → ‖L (deriv f z)‖ ≲[subp] A) :
    ‖L (f y)‖ ≲[subp] A * dist y x := by
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun a =>
    show _ = ‖L (f y) - L (f x)‖ by rw [a, sub_zero])) (meanValue (f := fun x => L (f x)) ?_)
  intro z a
  have k : Ev (0 ≤ dist z x ∧ dist z x ≤ dist y x) :=
    a.mono fun t => ⟨dist_nonneg, (convex_closedBall x (dist y x)).segment_subset
      (Metric.mem_closedBall_self dist_nonneg) (by simp) t⟩
  have d := h.diff (m.seg a)
  refine ⟨d.mono (fun u => L.differentiableAt.comp _ u),
    Budget.Bound.trans (.of_ev_eq (d.mono fun u => ?_)) (b z (m.seg a) (by ugrow [k]))⟩
  rw [← norm_deriv_eq_norm_fderiv]
  exact congrArg _ (L.hasFDerivAt.comp_hasDerivAt _ u.hasDerivAt).deriv

lemma linear (e : Ev (L (f x) = 0)) (m : Mist y x) :
    ‖L (f y)‖ ≲[subp] dist y x := by
  simpa using h.step L e m (fun _ n _ => ((h.der n).map L).val)

lemma square (e : Ev (L (f x) = 0)) (u : Ev (L (deriv f x) = 0)) (m : Mist y x) :
    ‖L (f y)‖ ≲[subp] (dist y x) ^ 2 := by
  simpa only [sq] using h.step L e m (fun _ n b => (h.der.linear L u n).trans b)

lemma cube (e : Ev (L (f x) = 0)) (u : Ev (L (deriv f x) = 0))
    (t : Ev (L (deriv (deriv f) x) = 0)) (m : Mist y x) :
    ‖L (f y)‖ ≲[subp] (dist y x) ^ 3 :=
  h.step L e m (fun _ n b => (h.der.square L u t n).trans (b.pow 2))

end Dew

namespace Deck

/-! ## Oscillatory integral -/

structure Osc (d : Hy Deck) (f : Hy (ℝ → ℂ)) (b : Hy ℝ) : Prop where
  dew : Dew d.t f
  start : Ev (f d.t = 0)
  rate : Ev (deriv f d.t = b)
  chirp : Ev (b = 0) → Ev ((deriv (deriv f) d.t).re = 0)
  sign {q : Hy ℝ} : Mist q d.t → Ev (0 ≤ (f q).im)
  std : Std 2 b

def tone (r : ℝ) (f : ℝ → ℂ) (q : ℝ) := cis r (f q)

def damp (r : ℝ) (f : ℝ → ℂ) (q : ℝ) := Real.exp (-(f q).im / r)

def chordSum (d : Deck) (r : ℝ) (f : ℝ → ℂ) := d.collect r (tone r f)

def mass (d : Deck) (r : ℝ) (f : ℝ → ℂ) := d.collect r (damp r f)

variable {d : Hy Deck} {f : Hy (ℝ → ℂ)} {b q : Hy ℝ}
namespace Osc

variable (h : Osc d f b)
include h

section
omit [Early] [Slow]

lemma shift (m : Mist q d.t) : Mist (deriv f q) (Complex.ofReal b) :=
  (h.dew.der.mist m).trans (.of_eq h.rate)

lemma diff : Ev (∀ q ∈ d.Ring r, DifferentiableAt ℝ f q) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun w => h.dew.diff (ring_mist w)

lemma cont : Ev (ContinuousOn f (d.Ring r)) :=
  h.diff.mono fun t _ w => (t _ w).continuousAt.continuousWithinAt

lemma cont_D : Ev (ContinuousOn (deriv f) (d.Ring r)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun w =>
    (h.dew.der.diff (ring_mist w)).mono fun t => t.continuousAt.continuousWithinAt

lemma cont_tone : Ev (ContinuousOn (tone r f) (d.Ring r)) :=
  h.cont.mono fun t => by unfold tone cis; fun_prop

end

lemma tone_sum : Tray d (d.chordSum r f) (tone r f) :=
  .of_cont h.cont_tone

omit [Early] [Slow] in
lemma cont_damp : Ev (ContinuousOn (damp r f) (d.Ring r)) :=
  h.cont.mono fun t => by unfold damp; fun_prop

lemma damp_sum : Tray d (d.mass r f) (damp r f) :=
  .of_cont h.cont_damp

lemma warm (m : Mist q d.t) : Ev (damp r f q ≤ 1) :=
  ((h.sign m).and pitch.1).mono fun t => Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.1) t.2.le)

lemma soft (m : Mist q d.t) : Ev (‖tone r f q‖ ≤ 1) :=
  (h.warm m).mono fun t => by simpa [tone, damp, cis, Complex.norm_exp] using t

/-! ### Off diagonal -/

def primitive (r : ℝ) (f : ℝ → ℂ) (q : ℝ) := (-Complex.I * r) * tone r f q

omit h [Zoom] [Depth] [Early] [Slow] in
lemma has_primitive {f : ℝ → ℂ} {q r} (c : DifferentiableAt ℝ f q) (p : 0 < r) :
    HasDerivAt (primitive r f) (deriv f q * tone r f q) q := by
  let z := Complex.I
  have t := ((((c.hasDerivAt.const_mul z).div_const (r : ℂ)).cexp).const_mul (-z * r))
  convert! t using 1
  show _ = _ * (tone r f q * (z * deriv f q / r))
  have e : (r : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  field_simp
  rw [Complex.I_sq]
  ring

def edge (d : Deck) (r : ℝ) (f : ℝ → ℂ) := primitive r f (d.upper r) - primitive r f (d.lower r)

lemma ftc : Tray d (edge d r f) (fun q => deriv f q * tone r f q) := by
  unfold Tray
  filter_upwards [h.diff, h.cont_D, h.cont_tone, rising (d := d), pitch.1] with _ t a b l p
  have c := a.mul b
  have u : uIcc (d.lower r) (d.upper r) = d.Ring r := uIcc_of_le l
  rw [← u] at c t
  exact ⟨c, (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x w => has_primitive (t x w) p) c.intervalIntegrable).symm⟩

omit h [Zoom] [Depth] [Early] [Slow] in
lemma triangle {E : Type} [NormedAddCommGroup E] (x y : Hy E) :
    Ev (‖x‖ ≤ ‖x - y‖ + ‖y‖) := .of_forall (norm_le_norm_sub_add _ _)

lemma rim : ‖edge d r f‖ ≲[subp] r := by
  have t := h.soft (ring_mist (q := d.upper r) (rising.mono fun k => ⟨k, le_rfl⟩))
  have s := h.soft (ring_mist (q := d.lower r) (rising.mono fun k => ⟨le_rfl, k⟩))
  have e : Ev (0 ≤ ‖edge d r f‖ ∧ ‖edge d r f‖ ≤ |r| + |r|) := by
    filter_upwards [t, s] with _ a b
    refine ⟨norm_nonneg _, (norm_sub_le ..).trans ?_⟩
    simp [primitive]; exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) a)
      (mul_le_of_le_one_right (abs_nonneg _) b)
  ugrow [e]

lemma ripple : ‖(b : ℂ) * d.chordSum r f - edge d r f‖ ≲[subp] δₘ * δₘ := by
  have c : Tray d ((b : ℂ) * d.chordSum r f) (fun q => (b : ℂ) * tone r f q) :=
    h.tone_sum.map (ContinuousLinearMap.mul ℝ ℂ b)
  refine (c.sub h.ftc).bound (fun q w => ?_)
  simp only [← sub_mul, norm_mul]
  have m := ring_mist w
  ugrow [(h.shift m).symm.sub, h.soft m]

lemma off (e : Ev (b ≠ 0)) : ‖d.chordSum r f‖ ≺[subp] δₕ := by
  have k := triangle ((b : ℂ) * d.chordSum r f) (edge d r f)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at k
  ugrow [k, h.ripple, h.rim, pitch, full h.std e]

/-! ### Stationary -/

variable (e : Ev (b = 0))
include e

section
omit [Early] [Slow]

lemma stop : Ev (deriv f d.t = 0) :=
  (h.rate.and e).mono fun t => by rw [t.1, t.2, Complex.ofReal_zero]

lemma real (m : Mist q d.t) : ‖(f q).re‖ ≲[subp] (dist q d.t) ^ 3 :=
  h.dew.cube Complex.reCLM (h.start.mono (fun z => by rw [z, map_zero]))
    ((h.stop e).mono (fun z => by rw [z, map_zero])) (h.chirp e) m

lemma imag (m : Mist q d.t) : ‖(f q).im‖ ≲[subp] (dist q d.t) ^ 2 :=
  h.dew.square Complex.imCLM (h.start.mono (fun z => by rw [z, map_zero]))
    ((h.stop e).mono (fun z => by rw [z, map_zero])) m

end

omit h e [Zoom] [Depth] [Early] [Slow] in
lemma turn (r : ℝ) (f : ℝ → ℂ) (q : ℝ) :
    tone r f q - damp r f q = damp r f q * (Complex.exp (Complex.I * ↑((f q).re / r)) - 1) := by
  rw [mul_sub, mul_one]
  congr 1
  rw [tone, cis, damp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

lemma blur (m : Mist q d.t) : ‖tone r f q - damp r f q‖ ≲[subp] r ^ (0.2 : ℝ) := by
  let z : Hy ℂ := Complex.I * ↑((f q).re / r)
  have l : ‖z‖ ≲[subp] r ^ (0.2 : ℝ) := by
    have a := h.real e m
    simp [z] at a ⊢
    ugrow [a, m.bound, pitch]
  have p : Ev (‖z‖ ≤ 1) := by ugrow [l, pitch]
  have t : Ev (‖tone r f q - damp r f q‖ ≤ 2 * ‖z‖) := by
    filter_upwards [p, h.warm m] with _ s k
    rw [turn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < damp r f q from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) k).trans (Complex.norm_exp_sub_one_le s)
  ugrow [t, l]

lemma stationary : ‖d.chordSum r f - d.mass r f‖ ≺[subp] δₕ := by
  have k := (h.tone_sum.sub (h.damp_sum.map Complex.ofRealCLM)).bound
    (fun _ w => h.blur e (ring_mist w))
  simp only [Complex.ofRealCLM_apply] at k
  ugrow [k, pitch]

lemma core (q : Hy ℝ) (w : Ev (q ∈ Icc d.t (d.t + δₕ))) : Ev (Real.exp (-1) ≤ damp r f q) := by
  have a : Ev (dist q d.t ≤ δₕ) := w.mono fun t => by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.1)]; exact sub_le_iff_le_add'.mpr t.2
  have n : Ev (0 ≤ dist q d.t) := .of_forall dist_nonneg
  have m := h.imag e (q := q) (by unfold Mist; ugrow [a, n, pitch])
  simp only [Real.norm_eq_abs] at m
  exact (show Ev (-1 ≤ -(f q).im / r) by ugrow [a, n, m, pitch]).mono Real.exp_le_exp.mpr

lemma strong : δₕ ≲[subp] d.mass r f := by
  have c : Ev (∀ q ∈ Icc d.t (d.t + δₕ), Real.exp (-1) ≤ damp r f q) :=
    ev_forall.mpr fun q => ev_imp.mpr (h.core e q)
  have u : Ev (0 ≤ δₕ ∧ δₕ ≤ δₘ) := ev_and.mpr ⟨by ugrow [pitch], by ugrow [pitch]⟩
  have l : Ev (δₕ * Real.exp (-1) ≤ d.mass r f) := by
    filter_upwards [c, u, h.damp_sum] with _ k p t
    have x : d.lower r ≤ d.t := sub_le_self _ (p.1.trans p.2)
    have y := le_add_of_nonneg_right (a := d.t) p.1
    have z : d.t + δₕ ≤ d.upper r := add_le_add le_rfl p.2
    rw [t.eq]
    refine le_trans ?_ (intervalIntegral.integral_mono_interval x y z
      (.of_forall fun _ => (Real.exp_pos _).le) t.integral)
    simpa using intervalIntegral.integral_mono_on y intervalIntegrable_const
      (t.integral.mono_set (by
        rw [uIcc_of_le y, uIcc_of_le (x.trans (y.trans z))]
        exact Icc_subset_Icc x z)) k
  have p := Real.exp_pos (-1)
  ugrow [p, u, l]

end Osc

namespace Osc

variable {x : Hy ℝ} {L : Hy (ℂ →L[ℝ] ℝ)} (h : Osc d f b) (s : Std 2 L)
  (m : d.polarity * x - L (d.chordSum r f) ≺[subp] δₕ)

omit [Depth] [Early] [Slow] in
lemma polarity : d.polarity ≐[subp] 1 := by
  have e : Ev (|d.polarity| = 1) := .of_forall (by intro; unfold Deck.polarity; split <;> simp)
  ugrow [e]

include h s m

lemma cancel (e : Ev (b ≠ 0)) : x ≺[subp] δₕ := by
  have a := post_std (x := d.chordSum r f) (.refl _) s
  simp only [Real.norm_eq_abs] at a
  have k := triangle (d.polarity * x) (L (d.chordSum r f))
  simp only [Real.norm_eq_abs] at k
  ugrow [k, m, a, h.off e, polarity (d := d)]

lemma detect (e : Ev (b = 0)) (z : Ev (L 1 ≠ 0)) : δₕ ≲[subp] x := by
  have a := post_std (x := d.chordSum r f - d.mass r f) (.refl _) s
  have l := full (by ustd [s]) z
  have u : Ev (L (d.mass r f) = d.mass r f * L 1) :=
    .of_forall (by intro; simpa using L.map_smul (d.mass r f) 1)
  simp only [map_sub, Real.norm_eq_abs] at a
  have k := triangle (L (d.mass r f)) (L (d.chordSum r f))
  have t := triangle (L (d.chordSum r f)) (d.polarity * x)
  simp only [Real.norm_eq_abs] at k t
  ugrow [k, t, m, a, u, l, h.stationary e, h.strong e, polarity (d := d)]

end Osc

/-! ## Mixed test wins -/

variable {j n : ℕ} [CurvatureAPI] [ConformalAPI] [Flight.TrailTheory]
namespace Live

variable {p : Hy KeyPair} (h : Live d p)
include h

lemma osc : Osc d (d.ink p.phase) (d.speed p) where
  dew := h.melody.dew
  std := h.speed_std
  sign := h.melody.sign
  start := (h.melody.angle.and h.ok).mono fun t => t.1.start t.2
  rate := (h.melody.angle.and h.ok).mono fun t => t.1.rate t.2
  chirp e := by
    filter_upwards [h.melody.angle, h.staff 0, h.gd, e] with _ a b c v using a.chirp b c v

variable (l : j + 8 ≤ n)
include l

/-- Upon integration, the measured response (scaled and signed)
is thus close to the predicted slot flash with the carrier integral. -/
lemma signal :
    ‖r ^ j • (d.polarity • d.measured n j p) - d.glimmer j p
      (d.chordSum r (d.ink p.phase))‖ ≲[subp] δₘ * δₘ :=
  let a := Tray.slit h.toSession (h.relay l) (fun _ w e => h.off w e j)
  let t := (a.map (r ^ j • ContinuousLinearMap.id ℝ (Slot j))).sub
    (h.osc.tone_sum.map (d.glimmer j p))
  t.bound (fun _ w => (h.flash j (ring_mist w)).sub)

lemma win {L : Hy (Slot j →L[ℝ] ℝ)} (s : Std 2 L) : Win d n L p := by
  have t : Std 2 (L.comp (d.glimmer j p)) := by ustd [s, h.standard j]
  have m : d.polarity * (r ^ j * L (d.measured n j p)) - (L.comp (d.glimmer j p))
    (d.chordSum r (d.ink p.phase)) ≺[subp] δₕ := by
    have k := post_std (h.signal l) s
    simp only [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs, show ∀ (a : ℝ) (d : Deck) (b : ℝ),
      a ^ j * (d.polarity * b) = d.polarity * (a ^ j * b) from fun _ _ _ => mul_left_comm ..] at k
    simp only [ContinuousLinearMap.comp_apply]
    ugrow [k, pitch]
  exact ⟨fun e z => h.osc.detect t m e
    (by simpa only [ContinuousLinearMap.comp_apply, glimmer_one]), h.osc.cancel t m⟩

end Live
end Deck
end

/-! ## Probe threshold reassembled -/

variable [Flight.TrailTheory] [PacketAPI] [Gravity.API] [CurvatureAPI] [ConformalAPI] [GeometryAPI]

theorem Deck.passes {j n : ℕ} (l : j + 8 ≤ n) : ∀ᶠ k in atTop, Pass (Deck.Q j) n k := by
  apply pass
  intro _ _ _ _ s e D lab std valid hide
  let d : Hy Deck := ⟨e.1, s⟩
  change Ev (d.SetUp ∧ GoalSlot e.2) at valid
  change Hidden n d.s (d.observe j) e.2 D at hide
  have h : Deck.Session d := ⟨by unfold d; ustd [std, lab.std], lab, valid.left⟩
  exact Deck.Test.block h hide (by ustd [std]) valid.right (fun _ m => m.win l (by ustd [hide.std]))

theorem makeProbe : Probe.API where
  threshold n _ := by
    let s := {j | j + 8 ≤ n}
    have f : s.Finite := (finite_Iic n).subset (fun j e => le_trans (Nat.le_add_right ..) e)
    have t : ∀ᶠ k in atTop, ∀ j ∈ s, Pass (Plane.Q j) n k ∧ Pass (Deck.Q j) n k :=
      (eventually_all_finite f).mpr fun _ l =>
        (Plane.passes (le_trans (by omega) l)).and (Deck.passes l)
    obtain ⟨k, w, p, h⟩ :=
      (t.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (ceiling n)))).exists
    refine ⟨k, Flight.rate k, by unfold Flight.rate; positivity, ?_⟩
    intro _ _ e _ m a b F c
    have u : Permit k _ _ m F := ⟨h, a, b, e, c⟩
    constructor
    · intro _ _ _ ha _ hj _ hf
      exact Plane.rule (w _ hj).1 u ha hj hf
    · intro _ _ _ _ _ _ _ ha ht hl hr hk _ hj
      exact Deck.rule (w _ hj).2 u ha ht hl hr hk hj

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Probe.Gaussian.makeProbe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
