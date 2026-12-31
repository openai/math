module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Ascent
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Reel.PacketInteractions

/-!
# Delivering stress

Here we connect the scripted signal to the actual echo.
The Late data must initiate with a stress symbol giving
the desired output on propagation. At the same time it must
approximate the mixed interaction. We show both: the stress
`send` gives exact output, and the profile estimates let us
use it at little cost instead of the actual averaged stress.

## Scripted wave through prefinal slots

At a fixed label and all angles fixed we propagate the signal:
given agreement on the far side of a stroke, the advanced density
pass means the same reading is used in front, and the retarded pass
gives the stress in front. Thus we can propagate all the way back
with no averages. The late flight returns the **averaged** version;
at the root the only angle dependence in our signal prescription
is the window weight. See `Ready.collapse`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

namespace Flight
open Matrix FirstVariation
variable {b : Flight w J} {s : Score w J} {probe : I}
variable {a b' : 𝓡} {c : Signal I J} {θ : Masks.Ang I} {j : Fin J}

omit [Fintype I] [DecidableEq I] in
theorem Signal.play_congr (c : Signal I J) {a b M N} (e : EqOn M N (uIcc a b)) (i) :
    c.play a b i M = c.play a b i N := by
  have p : Stroke.pair a b M (c.listen i) = Stroke.pair a b N (c.listen i) :=
    intervalIntegral_congr fun _ ht => by rw [e ht]
  unfold Signal.play; rw [p]

/-- Stress `S` agrees with the signal evaluated on test `M`. -/
structure Returns (a b : 𝓡) (c : Signal I J) (θ : Masks.Ang I) (i : Slot J)
    (M S : 𝓡 → AsymptoticMatrix3) : Prop where
  lit : c.window θ ≠ 0 →
    NearlyInternalOn (c.listen i) (uIcc a b) ∧ NearlyInternalOn (c.paint i) (uIcc a b)
  val : EqOn S (fun t => c.window θ • c.play a b i M t) (uIcc a b)

open Stroke

omit [Fintype I] [DecidableEq I] in
theorem Returns.through {r : Stroke} {M S M' S'}
    (h : Returns a b' c θ j.succ M' S')
    (good : r.Good (uIcc a b'))
    (hm : NearlyInternalOn M (uIcc a b'))
    (early : EqOn M' (r.carry a M) (uIcc a b'))
    (late : EqOn S (r.pass a S') (uIcc a b'))
    (hv : c.window θ ≠ 0 →
      EqOn (c.listen j.castSucc) (r.pass b' (c.listen j.succ)) (uIcc a b'))
    (hw : c.window θ ≠ 0 →
      EqOn (c.paint j.castSucc) (r.pass a (c.paint j.succ)) (uIcc a b')) :
    Returns a b' c θ j.castSucc M S where
  lit nz :=
    ⟨(good.pass_ni right_mem_uIcc (h.lit nz).1).congr (hv nz),
     (good.pass_ni left_mem_uIcc (h.lit nz).2).congr (hw nz)⟩
  val := by
    intro t ht
    change S t = _ • _
    rw [late ht]
    by_cases nz : c.window θ = 0
    · have z := good.pass_scale (a := 0) left_mem_uIcc (.const 0)
        (C := S') (fun _ hu => (h.val hu).trans (by simp [nz])) ht
      simpa [nz] using z
    rw [Signal.play, hw nz ht]
    obtain ⟨hl, hp⟩ := h.lit nz
    have pair_eq : pair a b' M (c.listen j.castSucc) =
        pair a b' M' (c.listen j.succ) := by
      refine Eq.trans ?_ ((good.pair_pass' left_mem_uIcc right_mem_uIcc hm hl).trans ?_)
      · exact intervalIntegral_congr fun _ hu => by rw [hv nz hu]
      · exact intervalIntegral_congr fun _ hu => by rw [early hu]
    rw [pair_eq, smul_smul]
    exact good.pass_scale left_mem_uIcc hp
      (fun _ hu => (h.val hu).trans (smul_smul ..)) ht

namespace Ready
variable [Params] (h : b.Ready s probe)
include h

/-- One-slot pre-average return is the retarded stroke pass. -/
theorem pass {i : Slot J} {y : Venue I} (hy : y.1 ∈ w.W) (S) :
    EqOn (w.pathM y ((b.cup i).via (b.m i) S))
      ((b.stroke i y).pass w.start (w.pathM y S)) w.U := by
  intro t ht
  have g := h.tread (i := i) hy
  by_cases e : s.Active i y
  · have z : (b.cup i).drift = 0 := by rw [SingleAngleGeometry.drift, h.path.zero, mul_zero]
    have l : w.pathM y (b.cup i).L t = (b.stroke i y).L t :=
      h.station.L_eq hy e (b.m i) ht
    have p (v) : (b.cup i).pathSolve y v t = (b.stroke i y).instant v t := by
      simp only [SingleAngleGeometry.pathSolve, z, l]
      simp [World.pathM, instant]
    rw [(g.active e).via _ t ht, via, p]; rfl
  · rw [(g.quiet e).via S t ht]
    exact (pass_idle (g.silent e ht)).symm

theorem goodI {i : Slot J} {y : Venue I} (hy : y.1 ∈ w.W)
    (sub : uIcc a b' ⊆ w.U) (ne : a ≠ b') :
    (b.stroke i y).Good (uIcc a b') :=
  let g := h.good hy
  ⟨col_uniqueDiffOn_uIcc ne, ordConnected_uIcc, g.reg.mono sub, fun _ t => g.det _ (sub t),
    g.nreg.mono sub, fun _ t => g.tan _ (sub t)⟩

variable {D : DifferentialLayer.Defo w.Sym} {x : AsymptoticVector3} {T : DifferentialLayer.Mat3 w.Sym}
variable (d : b.Varies s 0 D) (hx : x ∈ w.W)
include d hx

local notation "M" => b.test (b.early s D)
local notation "endpt" => Fin.last J

/-- Agreement propagates before averaging. -/
theorem wave (ne : w.start ≠ b') (send : b.Sends b' x c) (sub : uIcc w.start b' ⊆ w.U)
    (last : ∀ t ∈ uIcc w.start b', w.pathM (x, θ) T t =
      c.window θ • c.play w.start b' endpt (M (endpt).castSucc (x, θ)) t)
    (i : Slot J) :
    Returns w.start b' c θ i (M i.castSucc (x, θ)) (w.pathM (x, θ) (b.replay T i.castSucc)) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [replay_last]
    exact ⟨fun _ => ⟨send.listen, send.paint⟩, fun _ => last _⟩
  | cast j ih =>
    rw [replay_step]
    exact ih.through (r := b.stroke j.castSucc (x, θ)) (h.goodI hx sub ne)
      ((h.solo.ok.world.pathM hx _).ni.mono sub)
      (((h.early d).carry j.castSucc (x := (x, θ)) hx).mono sub)
      ((h.pass hx _).mono sub)
      (fun nz => send.in_pass θ nz j)
      (fun nz => send.out_pass θ nz j)

/-- For the early variation we have a relative frame test at each slot.
If we initiate the late flight with stress at the final slot according
to the windowed signal prescription, at the root we get exactly that
prescription with the angle-averaged window, at the **root** test. -/
theorem collapse (ne : w.start ≠ b') (stop : b' ∈ w.U)
    (send : b.Sends b' x c)
    (last : DifferentialLayer.MPred (s.stack.pref (endpt).castSucc) T)
    (tail : ∀ φ, ∀ t ∈ uIcc w.start b', w.pathM (x, φ) T t =
      c.window φ • c.play w.start b' endpt (M (endpt).castSucc (x, φ)) t)
    (lX) (t) (ht : t ∈ uIcc w.start b') :
    w.pathM (x, θ) ((b.late s lX T).S 0) t =
      Masks.mean c.window • c.play w.start b' 0 (M 0 (x, θ)) t := by
  have sub := h.solo.ok.ord.uIcc_subset h.solo.ok.start stop
  -- At the root, test and returned stress are angle independent.
  have same {r} (hr : DifferentialLayer.MPred (s.stack.pref 0) r) (φ ψ) :
      EqOn (w.pathM (x, φ) r) (w.pathM (x, ψ) r) (uIcc w.start b') :=
    fun v hv => Matrix.ext fun i j => h.solo.ok.world.eq_of_indep
      (p := (v, x, ψ)) ⟨sub hv, hx, trivial⟩ fun k _ => (hr i j).1 k (Fin.zero_le _)
  have root (φ) : EqOn (M 0 (x, φ)) (M 0 (x, θ)) (uIcc w.start b') :=
    let p := h.solo.ok.pref_inv (i := 0) (Fin.zero_le _)
    same (p.matMul (h.varies d _).pref.1 (p.adjugate (h.F 0).1)) φ θ
  let js : List I := Finset.univ.toList
  have hall : ∀ j, j ∈ js := by simp [js]
  have r := h.delay lX last hall 0
  refine (same r.1 θ 0 ht).trans ?_
  -- Late flight's root stress is precisely the average.
  rw [r.root, Masks.hear_mat h.solo.ok.world hx (sub ht),
    Masks.mean, ← Masks.avg_stress js send.ni]
  refine congrArg (fun f => Masks.avg js f 0) (funext fun φ => ?_)
  exact ((h.wave d hx ne send sub (tail φ) 0).val ht).trans
    (congrArg (c.window φ • ·) (congrFun (c.play_congr (root φ) 0) t))

end Ready
end Flight
end PressureFeedback.NonlinearStack

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

open FirstVariation
open Stress

namespace Reel

variable [p : Params] (d : Reel w J)

/-! ## Scaling

Zoom goes from physical units to cell units.
-/

/-- Square of inverse wavelength in the final cell. -/
def rate := cpowN (2 * d.k)

def zoom : w.Sym := A.const d.rate
def shrink : w.Sym := A.const (cpowN (-(2 * d.k)))

omit p in
theorem zoom_shrink : d.zoom * d.shrink = 1 := by
  rw [zoom, shrink, rate, ← map_mul, ← cpowN_add, add_neg_cancel]
  simp

theorem rate_eq : d.rate = d.tau * d.tau * ShearAmplifier.gain := by
  change cpowN _ = _ * cpowN Expo.gain
  rw [Studio.tau, ← cpowN_add, ← cpowN_add]
  congr 1; rw [logSeed]; ring

theorem Valid.zoom {d : Reel w J} (h : d.Valid) :
    d.s.stack.ei (Fin.last J).castSucc ^ 2 = d.zoom := by
  change (A.const (d.s.ell _)⁻¹ : w.Sym) ^ 2 = A.const (cpowN _)
  rw [h.ell, cpowN_neg, inv_inv, sq, two_mul, cpowN_add, map_mul]

/-!
## The stress we choose to send

This is right at the interface supported by the flight:
a windowed signal returned at the final cell yields
the prescribed ring at the root. To use this signal
`collapse` theorem, we must have the return as an actual
symbol on the workspace; not just linewise data.
We build it as an averaged portrait. Instead of pairing the pilot
with the actual seed, we pair it with a trimmed seed: plus component
only, clipped. This will make the comparison exactly a matter of
the cut error and the launch term.

We get agreement with the signal by the painting rule in the
ready studio. Moreover, invariance across gates follows from
that of the signal window and of the early solution before
the final cell.
-/

/-- Replacement for the seed: velocity and contour of the clipped plus term only. -/
def cut :=
  d.capture d.plusRay fun q t => d.tau * d.plus q * (d.plusRay q).clip t

theorem ring_congr (x) {M N} (e : EqOn M N (uIcc w.start d.stop)) :
    d.setup.ring x M = d.setup.ring x N :=
  funext fun t => congrArg (Masks.mean (d.signal x).window • ·)
    (congrFun ((d.signal x).play_congr e 0) t)

namespace Response

variable {d} (h : d.Response)

/-- Seed. -/
def a : d.Packet := ⟨_, _, _, _, h.toValid, h.seed⟩

/-- Pilot. -/
def b : d.Packet := ⟨_, _, _, _, h.toValid, h.pilot⟩

/-- Prescribed return at the final cell:
pair trimmed seed with pilot, average, use physical units. -/
def send := d.shrink • (d.portrait d.cut h.b.field).map d.cell.avg

include h

theorem span : uIcc w.start d.stop ⊆ w.U :=
  h.world.ord.uIcc_subset h.world.start h.stop

theorem cut_take (z : d.Run) :
    z.Notes 1 d.cut
      ((d.tau * d.plus z.q * (d.plusRay z.q).clip z.t) • still (d.plusRay z.q) z.t z.y) :=
  have g : d.Inks w (fun q t _ => d.tau * d.plus q * (d.plusRay q).clip t) :=
    ((World.Nice.const _).mul h.plusAmp).mul h.plus.clip
  h.capture h.plus g z

theorem pilot_take (z : d.Run) :
    z.Notes 1 h.b.field
      ((d.tau * d.tune z.q) • still (d.plusRay z.q) z.t z.y) := by
  rw [mul_smul, ← IsScalarTower.algebraMap_smul 𝓒 (d.tune z.q)]
  exact ⟨(h.pilot.plays z).1, h.pilot.contour z⟩

theorem portrait (z : d.Run) (x) :
    z.readM x ((d.portrait d.cut h.b.field).map d.cell.avg) =
      d.rate • (d.plus z.q * d.level z.q) • (d.film z.q).color (d.plusRay z.q) z.t := by
  have l : z.Live ∨ d.tau * d.plus z.q = 0 := or_iff_not_imp_left.mpr fun g => by
    rw [(h.off _ ⟨z.base, g⟩).1, mul_zero]
  refine (h.power z (a := d.cut) (b := h.b.field) (α := d.tau * d.plus z.q)
    (β := d.tau * d.tune z.q) (r := d.plusRay z.q)
    (fun y => h.cut_take (z.atY y)) (fun y => h.pilot_take (z.atY y)) l x).trans ?_
  rw [d.rate_eq, tune, smul_smul]
  exact congrArg₂ (· • ·) (by ring) rfl

theorem sends_color (z : d.Run) (x) :
    z.readM x h.send =
      (d.plus z.q * d.listen z.q (d.test z.q)) •
        (d.film z.q).color (d.plusRay z.q) z.t := by
  change z.readM x (cpowN (-(2 * d.k)) • (d.portrait d.cut h.b.field).map d.cell.avg) = _
  rw [z.smul, h.portrait, smul_smul, rate, ← cpowN_add, neg_add_cancel, cpowN_zero, one_smul]
  rfl

private theorem sends_visit (z : d.Run) (x) :
    let c := d.signal (z.place x).1
    z.readM x h.send =
      c.window (z.place x).2 • c.play w.start d.stop (Fin.last J)
        (d.test (z.place x)) z.t := by
  intro c
  have e := h.paints (z.place x) z.loc (d.test z.q)
    (h.reg z.loc) (h.trace z.q) _ z.time
  have m : EqOn (d.test (z.place x)) (d.test z.q) (uIcc w.start d.stop) :=
    fun t ht => by
      have k := h.marks (z.rewind t (h.span ht)) x
      rw [Visit.path] at k
      exact k
  rw [h.sends_color, c.play_congr m]
  rw [z.base_place] at e
  exact e

/-- This choice really realizes the windowed signal. -/
theorem sends_law {q : Venue I} {t} (hq : q.1 ∈ w.W) (ht : t ∈ w.U) :
    w.pathM q h.send t =
      (d.signal q.1).window q.2 • (d.signal q.1).play w.start d.stop (Fin.last J) (d.test q) t :=
  have ⟨z, x, e⟩ := h.visit (p := (t, q)) ⟨ht, hq, trivial⟩
  have eq : q = z.place x := congrArg Prod.snd e
  have et : t = z.t := congrArg Prod.fst e
  by rw [eq, et, ← z.path]; exact h.sends_visit z x

private theorem gate_send {q : Venue I} {t i a} (hq : q.1 ∈ w.W)
    (ht : t ∈ w.U) (g : q ∈ d.s.gate i a) :
    w.pathM (q.1, q.2 + a) h.send t = w.pathM q h.send t := by
  have step {M} (hm : DifferentialLayer.MPred d.prior M) :
      EqOn (w.pathM (q.1, q.2 + a) M) (w.pathM q M) (uIcc w.start d.stop) :=
    fun u hu => Matrix.ext fun j k =>
      (hm j k).2 (u, q) ⟨h.span hu, hq, trivial⟩ i a g
  have e : EqOn (d.test (q.1, q.2 + a)) (d.test q) (uIcc w.start d.stop) := step h.mark
  refine (h.sends_law (q := (q.1, q.2 + a)) hq ht).trans
    (Eq.trans ?_ (h.sends_law hq ht).symm)
  exact congrArg₂ (· • ·) (h.gate q hq i a g) (congrFun ((d.signal q.1).play_congr e _) t)

/-- Independence to enter the late leg. -/
theorem sends_prior : DifferentialLayer.MPred d.prior h.send := by
  intro i j
  constructor
  · exact Score.early_step.mpr ⟨d.s.early_last _, Score.slow_iff.mpr fun k hk =>
      (A.indep_const ..).mul (Score.indep_avg hk _)⟩
  · exact fun _ hp _ _ g => congrArg (fun M : AsymptoticMatrix3 => M i j)
      (h.gate_send hp.2.1 hp.1 g)

/-- Thus the flight gives the desired root stress. -/
theorem output (lX) {q : Venue I} (hq : q.1 ∈ w.W) :
    EqOn (w.pathM q ((d.b.late d.s lX h.send).S 0))
      (d.setup.ring q.1 (d.b.test d.early 0 q)) (uIcc w.start d.stop) := by
  intro t ht
  exact h.ready.collapse h.varies hq h.ordered.ne h.stop (h.sends q.1 hq)
    h.sends_prior (fun _ _ hu => h.sends_law hq (h.span hu)) lX t ht

end Response

/-!
## Scales for mixed terms

Weights are in cell units (logarithmic and up to tolls).
We work with two:

* product budget (seed times pilot) for the actual
  mixed velocity solution, and for the stress we're sending.
  After scaling back, this gives precisely what's needed
  to initiate the late solution: suppression at low rise.
* loss budget by which we're allowed to change the stress,
  with a saving even at high rise.
-/

/-- Actual interaction weight. -/
abbrev budget (σ) := d.seed + d.high σ

/-- Loss weight. -/
def loss (σ : ℝ) := 2 * d.k - blank + σ

section
variable {d} [Separated p]

omit [Scale] in
theorem saving : blank ≤ Expo.gain / 10 := by separate

variable {σ : ℝ} {E : Type} [AddCommGroup E] [Bundle w.box E] {x : E} {n : ℕ}

theorem launch_loss (a : Tube n (d.seed + d.thin σ) x) :
    Tube n (fix (d.loss σ)) x :=
  a.lift fun _ _ => by
    change logSeed d.k + (logSeed d.k + σ) ≤ d.loss σ
    rw [loss, logSeed]
    have g : blank ≤ Expo.gain := by separate
    tiny_linarith [g]

omit [Scale] in
private theorem fee1024 : toll 1024 ≤ Flight.lateFee := by unfold toll; separate

theorem Valid.late (h : d.Valid) {y : w.Sym} (a : Tube 1024 (d.budget σ) y) :
    (A.amp (after d.rise)).B (d.shrink * y) (σ + Flight.lateFee) := by
  have b : Tube 0 (fix (-(2 * d.k))) d.shrink := Tube.const (Pocket.powN _)
  exact (b.mul a).amp fun t z => by
    change toll 1024 + (-(2 * d.k) + (logSeed d.k + (logSeed d.k + (σ + d.rise t z)))) ≤ _
    rw [after, logSeed]
    split
    · rename_i e
      tiny_linarith [e, saving, (h.range t z).1, fee1024]
    · tiny_linarith [(h.range t z).2, fee1024]

theorem write_off (a : Tube 1024 (fix (d.loss σ)) x) :
    (Bundle.lift (Gauge.norm w.Sym)).B x (2 * d.k - blank + (σ + fee)) :=
  a.norm (by
    rw [loss, add_comm, add_assoc]
    gcongr
    exact fee1024.trans (by separate))

end

/-!
## Replacing the interaction stress

We estimate the gap between the averaged packet profile for seed and pilot
and the clean prescribed stress (`send`, zoomed into final-cell
units). The `gap_cost` saving for the removed part of the seed
note compensates pilot growth.
The negative (launch correction) is cheap simply because log rise
is zero at launch.
-/

/-- Weight with a saving at high rise. Only used as pointwise weight:
not itself suitable for pricing integrals. -/
def saved : Weight := fix (logSeed d.k + Expo.gain - blank) - d.rise

namespace Response
variable {d} (h : d.Response)

private theorem seed_dark : DifferentialLayer.SPred d.Dark h.a.field :=
  ⟨h.seed.dark.1, h.seed.darkContour⟩

include h

theorem cut_dark : DifferentialLayer.SPred d.Dark d.cut :=
  Seat.dark_of_notes (m := 1) fun z l => by
    simpa [(h.off _ ⟨z.base, l⟩).1] using h.cut_take z

theorem seed_take (z : d.Run) :
    z.Notes 1 h.a.field
      ((d.tau * d.plus z.q) • still (d.plusRay z.q) z.t z.y +
        d.tau • d.right z.q • still (d.minusRay z.q) z.t z.y) := by
  rw [mul_smul, ← smul_add, ← IsScalarTower.algebraMap_smul 𝓒 (d.plus z.q)]
  exact ⟨(h.seed.plays z).1, h.seed.contour z⟩

section
variable {z : d.Run} (l : z.Live)
include l

theorem plus_still : Pocket 1 0 (still (d.plusRay z.q) z.t z.y) :=
  ((h.pz l).fst.prod_same (h.pf l)).mono h.cheap

theorem minus_still : Pocket 1 (-z.fee d.rise) (still (d.minusRay z.q) z.t z.y) :=
  (h.mv l).prod_same (h.mf l)

theorem base_price : Pocket 1 (logSeed d.k) (d.tau * d.plus z.q) :=
  ((Pocket.powN _).right (h.plus_price l) :)

theorem cut_price :
    Pocket 3 (logSeed d.k)
      ((d.tau * d.plus z.q * (d.plusRay z.q).clip z.t) • still (d.plusRay z.q) z.t z.y) :=
  (((h.base_price l).right (h.pc l)).smul_right (h.plus_still l) :)

end

theorem cut_cost : Tube 3 d.seed d.cut :=
  Tube.notes h.layout.toOpen h.cut_dark fun t k => ⟨_, h.cut_take t, h.cut_price k⟩

/-- Difference of actual and desired seed pairs.
Subtract the rise to compensate pilot growth;
the minus mode decays, and the clip has already opened at high rise. -/
theorem gap_cost [Separated p] : Tube 3 d.saved (h.a.field - d.cut) := by
  refine Tube.notes h.layout.toOpen
    ⟨fun i => (h.seed_dark.1 i).sub (h.cut_dark.1 i), h.seed_dark.2.sub h.cut_dark.2⟩ ?_
  intro z l
  have sub {u v} (g : z.Notes 1 h.a.field u) (k : z.Notes 1 d.cut v) :
      z.Notes 1 (h.a.field - d.cut) (u - v) := ⟨g.1.sub k.1, g.2.sub k.2⟩
  refine ⟨_, sub (h.seed_take z) (h.cut_take z), ?_⟩
  change Pocket 3 (logSeed d.k + Expo.gain - blank - z.fee d.rise) (_ - _)
  rw [add_comm _ (d.tau • _), add_sub_assoc (d.tau • _)]
  refine Pocket.add_same ?_ ?_
  · have m := (h.right_price l).smul_left (h.minus_still l)
    have k : blank ≤ Expo.gain := by separate
    exact ((Pocket.powN (logSeed d.k)).smul m).mono (by tiny_linarith [k])
  · by_cases e : (d.plusRay z.q).clip z.t = 1
    · rw [e, mul_one, sub_self]; exact Pocket.zero
    have k : z.fee d.rise ≤ 0.9 * Expo.gain := (h.pair l).cut z.t z.time e
    rw [show (0.9 : ℝ) = 9 / 10 by norm_num] at k
    exact (((h.base_price l).smul_right (h.plus_still l)).sub (h.cut_price l)).mono
      (by tiny_linarith [k, saving])

end Response

omit [Params] in
theorem portrait_sub (v u t) :
    d.portrait v t - d.portrait u t = d.portrait (v - u) t := by
  simp only [portrait, Prod.fst_sub, Prod.snd_sub, mulVec_sub, DifferentialLayer.odot, sub_vecMulVec,
    vecMulVec_sub, sub_mul, sub_smul]
  abel

namespace Paid

variable {d} [Separated p] {σ} (h : d.Paid σ)
include h

theorem ground_cost : Tube 6 0 d.ground :=
  (h.shear_cost.sym h.bend_cost).drop_left

theorem portrait_cost {f u} (k : Tube 3 f u) :
    Tube 16 (f + d.high σ) (d.portrait u h.b.field) :=
  have a := ((h.F_cost (Fin.last J).succ).act k.vel).drop_left
  have b := ((h.F_cost (Fin.last J).succ).act h.pilotZ_cost.vel).drop_left
  ((a.sym b).add (((k.scalar.mul h.pilotF_cost).smul_mat h.ground_cost).drop_right) :)

omit [Separated p] in
theorem avg_cost {n f} {M : DifferentialLayer.Mat3 w.Sym} (k : Tube n f M) :
    Tube n f (Matrix.map M d.cell.avg) :=
  fun i j => by
    rw [Matrix.map_apply, h.avg]
    exact ((k.entry i j).mean _).mean _

theorem send_le :
    (A.amp (after d.rise)).mat3.B h.send (σ + Flight.lateFee) :=
  have b := h.avg_cost (h.portrait_cost h.cut_cost)
  fun i j => h.late (b.entry i j).pad

omit [Separated p] in
theorem seed_start : Tube 3 d.seed (A.start d.seedF) :=
  Tube.visits h.layout.toOpen fun z x => by rw [z.start]; exact h.seedF_cost.read _ x

theorem pilot_start : Tube 7 (d.thin σ) (A.start d.pilotF) :=
  Tube.visits h.layout.toOpen fun z x => by
    rw [z.start]
    refine (h.pilotF_cost.read _ _).mono ?_
    change logSeed d.k + (σ + d.log z.q w.start) ≤ logSeed d.k + σ
    rw [h.start z.q, add_zero]

theorem negative_cost : Tube 16 (fix (d.loss σ)) (h.a.negative h.b) :=
  launch_loss ((h.seed_start.mul h.pilot_start).smul_mat h.ground_cost).drop_right

theorem profile_gap :
    (Gauge.norm _).mat3.B ((h.a.profile h.b).map d.cell.avg - d.zoom • h.send)
      (2 * d.k - blank + (σ + fee)) := by
  have gap : Tube 16 (fix (d.loss σ)) (d.portrait (h.a.field - d.cut) h.b.field) :=
    (h.portrait_cost h.gap_cost).lift fun t y => by
      change logSeed d.k + Expo.gain - blank - d.rise t y +
        (logSeed d.k + (σ + d.rise t y)) ≤ d.loss σ
      rw [logSeed, loss]; tiny_linarith
  rw [Response.send, smul_smul, d.zoom_shrink, one_smul,
    ← Matrix.map_sub _ (map_sub _), Packet.profile, sub_right_comm, d.portrait_sub]
  exact write_off (h.avg_cost (gap.sub h.negative_cost)).pad

end Paid
end Reel
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
