module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Listen
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeSplittingAtPivot

/-! # The fast response in cell units

Returning from the displacement-velocity waves to the cell
solution, including solving through variation of the underlying
geometry. This is the accurate (not just leading-order)
solution: accurate at the level of the **formal** response —
we aren't including yet the remainders that go with exact dynamics.

As well as that solution (`back`, or after installing on the
tower as a real wave, `recall`) we take a pilot wave (`lead`),
its leading approximation using calibration; and likewise
in the cell field variables. These will be priced, including the
error of the prediction, in `FastPrice`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {J : ℕ}

open FirstVariation

namespace Reel

variable (d : Reel w J) [Params]

/-! ## Solving the accurate wave -/

/-- Metric source driving the seed solution. -/
def src (q) (t y) :=
  -act (d.shift q t y) (d.writeZ q t y).1

structure Solution (c : Venue I → Fix) : Prop extends d.InkFix w c where
  works (q) : q ∈ d.active →
    (c q).Works (d.film q) w.U w.start (d.duo q) (d.src q) Studio.cost
  cal (q) : q ∈ d.active →
    (c q).Calibrated (d.film q) w.U w.start d.stop (d.duo q) (d.src q)
      (d.test q) (d.dG d.b q (d.test q)) Studio.cost

/-- Choose the correction; dummy value if unsolvable (proved solvable in
the hypotheses of interest below). -/
def correction : Venue I → Fix :=
  open Classical in
  if h : ∃ c, d.Solution c then h.choose else fun _ => ⟨0, 0⟩

def coeff (q) := (d.correction q).coeff + (d.actuator q * 2⁻¹ : 𝓡)

/-- Add back the removed unstable coefficient, and apply actuator. -/
def back (q : Venue I) : Lag :=
  (d.correction q).z + (ShearAmplifier.gain * d.coeff q) • (d.plusRay q).z

def recall := d.lightLag w 1 d.back

namespace Response

variable {d} (h : d.Response)
include h

theorem src_ink : d.Inks w d.src :=
  (h.shift_ink.act (u := fun q t y => (d.writeZ q t y).1) h.writeZ.fst).neg

theorem src_off : d.EmptyAt w d.src := by
  intro q hq t ht y
  simp [src, h.shows.z_off _ hq t ht, act]

theorem correction : d.Solution d.correction := by
  have ex : ∃ c, d.Solution c := by
    obtain ⟨c, i, g⟩ := h.fix _ h.src_ink h.src_off
    exact ⟨c, i, fun q hq => (g q hq).1,
      fun q hq => (g q hq).2 _ (h.reg hq.1.1) (h.trace q)⟩
  rw [Reel.correction, dite_eq_left ex]; exact ex.choose_spec

theorem gain_ink : d.Inks w (fun q _ _ => ShearAmplifier.gain * d.coeff q) :=
  (World.Nice.const (ShearAmplifier.gain : 𝓒)).mul (h.correction.coeff.add
    (h.actuator.mul (World.Nice.const (2 : 𝓡)⁻¹)).ofReal)

theorem back_ink : d.Inks w d.back :=
  h.correction.z.add (h.gain_ink.weigh h.plus.z)

theorem back_off : d.EmptyAt w d.back := by
  intro q hq t ht y
  have c : (d.correction q).coeff = 0 := h.correction.coeff_off q hq t ht y
  simp [back, coeff, h.correction.z_off _ hq t ht, c, (h.off _ hq).2.2]

theorem recall : d.Clip 1 d.recall d.back := h.back_ink.clip (.one h.probe) h.back_off

theorem beat {z : d.Run} (l : z.Live) :
    (d.film z.q).Beat w.start z.t z.y (d.back z.q)
      (Pi.single 2 (d.pulseM z.q z.t z.y) -
       act (d.shift z.q z.t z.y) (d.writeZ z.q z.t z.y).1) 0 Stage.j := by
  have b := (h.correction.works z.q ⟨z.base, l⟩).sol _ z.time z.y
  have both := b.add ((h.plusStrike l).toBeat.smul (ShearAmplifier.gain * d.coeff z.q))

  refine (congrArg ((d.film z.q).Beat w.start z.t z.y (d.back z.q) · 0 Stage.j) ?_).mp both
  dsimp only
  rw [coeff, mul_add, add_smul, Stage.launch, ← add_assoc, sub_add_cancel,
    ← map_mul, ← Pi.single_smul', sub_eq_add_neg, add_comm]
  rfl

theorem equation :
    DifferentialLayer.lagZ d.cell.b A.prim d.G d.B d.recall =
      (d.pulse w - d.changeG *ᵥ (d.nominal w).1, 0) := by
  have p : d.DarkV (d.pulse w) := fun i => (h.pulse i).dark
  have v : d.DarkV (d.nominal w).1 := h.nominal.dark.1
  refine h.recall.equation_general h.screen ⟨p.sub (v.act _), Seat.Dark.zero⟩ ?_
  intro z l
  have k (x) : z.readM x d.changeG = d.shift z.q z.t z.y :=
    (z.sameM x h.changeG).trans (z.path ..)
  simp only [map_one, one_mul]
  exact ⟨_, _, h.beat l, (h.pulseChord z).sub ((h.nominal.plays z).1.act k), Visit.Note.zero⟩

end Response

/-! ## Lead approximation -/

def tune (q) := ShearAmplifier.gain * (d.level q * 2⁻¹)

/-- The calibrated approximation to the actual response.
Here we also have a contour to use for Echo. -/
def leadZ (q) := (d.tune q : 𝓒) • (d.plusRay q).z
def lead := d.lightLag w 1 d.leadZ
def leadF (q) (t y) := (d.tune q : 𝓒) * (d.plusRay q).f t y
def thread := d.light w 1 d.leadF

namespace Response

variable {d} (h : d.Response)
include h

theorem tune_ink : d.Inks w (fun q _ _ => (d.tune q : 𝓒)) :=
  ((World.Nice.const ShearAmplifier.gain).mul (h.level_ink.mul (World.Nice.const (2 : 𝓡)⁻¹))).ofReal

theorem leadZ_ink : d.Inks w d.leadZ :=
  h.tune_ink.weigh h.plus.z

theorem leadF_ink : d.Inks w d.leadF :=
  h.tune_ink.mul h.plus.contour

theorem leadZ_off : d.EmptyAt w d.leadZ := by
  intro q hq t _ y
  simp [leadZ, tune, h.level_off hq]

theorem leadF_off : d.EmptyAt w d.leadF := by
  intro q hq t _ y
  simp [leadF, tune, h.level_off hq]

theorem lead : d.Take d.film d.lead d.thread d.leadZ d.leadF where
  toClip := h.leadZ_ink.clip (.one h.probe) h.leadZ_off
  contour z := h.leadF_ink.note z (.one h.probe)
  darkContour := (h.leadF_ink.single h.probe h.leadF_off).dark
  strike z l := ⟨_, (h.plusStrike l).smul (d.tune z.q)⟩

end Response

/-! ## Through the geometry variation

Here we scale both the seed and response to their final sizes,
as displacement velocities. The corresponding solutions in
cell pivot variables are the record of each; but for the
accurate response, recording also has to take into account
that the transformation itself varies with the geometry.
-/

/-! ### Scaling -/

def seedZ := d.tau • d.nominal w
def driveZ := d.tau • d.recall
def pilotZ := d.tau • d.lead

def seedF := d.tau • d.filament
def pilotF := d.tau • d.thread

abbrev lag := DifferentialLayer.lagZ d.cell.b A.prim d.G d.B

/-! ### Return to the pivot unknown -/

abbrev record := Cell.fromLag d.cell d.pre d.v

abbrev Q := d.cell.frozen.km d.v
abbrev dQ := DifferentialLayer.jacobian d.cell.b (d.cell.h d.dv)

/-- Explicit correction in the potential. -/
def bias := DifferentialLayer.gram d.pre *ᵥ d.v + (1 / 2 : ℚ) •
    (DifferentialLayer.beta d.pre *ᵥ d.cell.h d.v)

def dBias :=
  (Cell.linGram d.pre d.dPre *ᵥ d.v + DifferentialLayer.gram d.pre *ᵥ d.dv)
    + (1 / 2 : ℚ) • (DifferentialLayer.beta d.pre *ᵥ d.cell.h d.dv)

/-- The geometry variation term of the transformation. -/
def kick (Z : DifferentialLayer.State w.Sym) : DifferentialLayer.State w.Sym :=
  let u := d.cell.h Z.1
  (d.dQ *ᵥ Z.1 + DifferentialLayer.jacobian d.cell.b d.dv *ᵥ u,
    (d.dQ *ᵥ u) ⬝ᵥ d.bias + (d.Q *ᵥ u) ⬝ᵥ d.dBias)

def fast : Fast w.box :=
  ⟨d.kick d.seedZ + d.record d.driveZ,
   d.record d.pilotZ⟩

/-! ### Basic conversion rules -/

omit [Params] in
theorem record_sub (u v) : d.record (u - v) = d.record u - d.record v :=
  eq_sub_of_add_eq ((Cell.fromLag_add ..).symm.trans (congrArg _ (sub_add_cancel u v)))

omit [Params] in
private theorem stretch (a : 𝓡) (x : w.Sym) : A.prim (a • x) = a • A.prim x :=
  (A.static_const _).prim_mul x

theorem record_seed : d.record d.seedZ = d.setup.seed.state := by
  dsimp only [record, seedZ, cell, pre, v, setup, Studio.play]
  exact Cell.fromLag_smul _ _ _ _ (stretch _) _

namespace Valid

variable {d} (h : d.Valid)
include h

theorem parent : d.cell.parent d.pre = d.pre :=
  Score.parent_eq (h.center.F _)

theorem product : d.post.1 = d.pre.1 * d.Q := by
  have k : d.cell.fChild d.pre d.v = d.post := h.center.child _
  rw [← k]; simp only [Cell.fChild, h.parent, Q]

theorem detQ : d.Q.det = 1 := by
  have e : d.pre.1.det = 1 := h.center.det _
  have g : d.post.1.det = 1 := h.center.det _
  rwa [h.product, det_mul, e, one_mul] at g

theorem record (z) :
    d.record z =
      (d.Q *ᵥ z.1 + DifferentialLayer.jacobian d.cell.b d.v *ᵥ d.cell.h z.1,
        z.2 + (d.Q *ᵥ d.cell.h z.1) ⬝ᵥ d.bias) := by
  simp only [Reel.record, Cell.fromLag, Cell.lagGradient, h.parent]
  rfl

theorem lag_smul (a : 𝓡) (u) :
    d.lag (a • u) = a • d.lag u := by
  have p : A.prim ∘ (a • u.1) = a • (A.prim ∘ u.1) := funext fun _ => stretch ..
  have e i (x : w.Sym) : d.cell.b i (a • x) = a • d.cell.b i x :=
    (h.ok.curved_fast _ _).real ..
  have j : DifferentialLayer.jacobian d.cell.b (a • u.1) =
    a • DifferentialLayer.jacobian d.cell.b u.1 :=
    Matrix.ext fun _ _ => e ..
  have g : DifferentialLayer.grad d.cell.b (a • u.2) = a • DifferentialLayer.grad d.cell.b u.2 :=
    funext fun _ => e ..
  simp only [lag, DifferentialLayer.lagZ, Prod.smul_fst, Prod.smul_snd, g, j, trace_smul]
  rw [p, mulVec_smul, mulVec_smul, ← smul_add, ← smul_sub]
  rfl

theorem lag_seed : d.lag d.seedZ = (d.setup.seed.cov, 0) := by
  rw [seedZ, h.lag_smul, lag, h.writer, Prod.smul_mk, smul_zero]
  rfl

theorem seed : d.Take d.film d.seedZ d.seedF (d.tau • d.writeZ) (d.tau • d.writeF) :=
  h.nominal.smul _

end Valid

namespace Response

variable {d} (h : d.Response)
include h

theorem dParent : d.cell.parent d.dPre = d.dPre :=
  Score.parent_eq (h.facts.varies _).pref

theorem lag_drive :
    d.lag d.driveZ = (d.setup.pulse - d.changeG *ᵥ d.seedZ.1, 0) := by
  rw [driveZ, h.lag_smul, lag, h.equation, Prod.smul_mk, smul_sub,
    ← mulVec_smul, smul_zero]
  rfl

theorem drive : d.Clip 1 d.driveZ (d.tau • d.back) :=
  h.recall.smul _

theorem pilot : d.Take d.film d.pilotZ d.pilotF (d.tau • d.leadZ) (d.tau • d.leadF) :=
  h.lead.smul _

end Response

/-! ## The fast solutions live on the probe harmonic -/

namespace Valid
variable {d} (h : d.Valid)
include h

theorem silence {a} (u : d.Single a) : d.cell.avg a = 0 := by
  rw [h.avg, u.tone h.layout.toOpen, map_zero]

theorem muted {a} (u : d.Dark a) : Muted d.setup a := by
  intro q hq k
  obtain ⟨z, x, rfl⟩ := h.visit hq
  exact u z (fun l => k (h.live z.q ⟨z.base, l⟩)) x

theorem song {a} (u : d.Single a) : Song d.setup a :=
  ⟨u.pitch.sane h.layout.toOpen ⟨1, by simp⟩, u.tone h.layout.toOpen, h.muted u.dark⟩

theorem state_song {x} (u : DifferentialLayer.SPred d.Single x) :
    DifferentialLayer.SPred (Song d.setup) x :=
  ⟨fun i => h.song (u.1 i), h.song u.2⟩

theorem Q : DifferentialLayer.MPred d.quiet d.Q :=
  h.quiet.frozen.km h.v

theorem gram : DifferentialLayer.MPred d.quiet (DifferentialLayer.gram d.pre) :=
  h.quiet.gram h.pre

theorem beta : DifferentialLayer.MPred d.quiet (DifferentialLayer.beta d.pre) :=
  h.quiet.beta h.pre

theorem bias : DifferentialLayer.VPred d.quiet d.bias :=
  h.quiet.addV (h.quiet.mulVec h.gram h.v) (h.quiet.ratV _ (h.quiet.mulVec h.beta (h.quiet.h h.v)))

theorem record_single {u V} (c : d.Clip 1 u V) : DifferentialLayer.SPred d.Single (d.record u) := by
  have a : d.SingleV u.1 := c.single.1
  rw [h.record, dotProduct_comm]
  exact ⟨(a.act h.Q).add (c.prim.act (h.quiet.frozen.jacobian h.v)),
    c.single.2.add ((c.prim.act h.Q).dot h.bias)⟩

theorem writes : DifferentialLayer.SPred d.Single d.setup.seed.state :=
  d.record_seed ▸ h.record_single h.seed.toClip

theorem pulseSingle : d.SingleV d.setup.pulse :=
  h.pulse.smul _

theorem static (i) : A.start (d.setup.pulse i) = d.setup.pulse i := by
  refine Visit.ext h.layout.toOpen fun z x => ?_
  have e := z.world.initial (d.setup.pulse i) (z.mem x)
  refine e.trans ?_
  change (z.rewind w.start z.world.start).read x (d.tau • d.pulse w i) =
    z.read x (d.tau • d.pulse w i)
  rw [map_smul, map_smul, h.pulseChord z i x, h.pulseChord (z.rewind ..) i x]
  rfl

end Valid

namespace Response
variable {d} (h : d.Response)
include h

theorem linGram : DifferentialLayer.MPred d.quiet (Cell.linGram d.pre d.dPre) :=
  h.quiet.linGram h.pre h.dPre

theorem dQ : DifferentialLayer.MPred d.quiet d.dQ :=
  h.quiet.frozen.jacobian (h.quiet.h h.dv)

theorem dBias : DifferentialLayer.VPred d.quiet d.dBias :=
  h.quiet.addV (h.quiet.addV (h.quiet.mulVec h.linGram h.v) (h.quiet.mulVec h.gram h.dv))
    (h.quiet.ratV _ (h.quiet.mulVec h.beta (h.quiet.h h.dv)))

theorem kick_single {u V} (c : d.Clip 1 u V) : DifferentialLayer.SPred d.Single (d.kick u) := by
  have a : d.SingleV u.1 := c.single.1
  unfold kick; dsimp only
  rw [dotProduct_comm _ d.bias, dotProduct_comm _ d.dBias]
  exact ⟨(a.act h.dQ).add (c.prim.act (h.quiet.frozen.jacobian h.dv)),
    ((c.prim.act h.dQ).dot h.bias).add ((c.prim.act h.Q).dot h.dBias)⟩

theorem wave_single : DifferentialLayer.SPred d.Single d.fast.X :=
  have a := h.kick_single h.seed.toClip
  have b := h.record_single h.drive
  ⟨fun i => (a.1 i).add (b.1 i), a.2.add b.2⟩

end Response
end Reel

/-! ## Returning the two displacement-velocity equations via dual numbers

We justify the formula for the response in cell variables.
Over dual numbers, we are just taking the record — the
transformation applies as long as the shear Jacobian determinant
is one, now over dual numbers. We need compatibility with the
cell oscillatory projections too; that's where we use that the
results are still on the probe harmonic.
-/

section
omit [Scale]

variable {A : Type} [CommRing A]

private theorem gram_pair (F dF : DifferentialLayer.Defo A) :
    DifferentialLayer.gram (FirstVariation.both F dF : DifferentialLayer.Defo (FirstVariation.Tgt
      A)) = FirstVariation.both (DifferentialLayer.gram F) (Cell.linGram F dF) :=
  FirstVariation.stereo_ext (Cell.base_gram _) (Cell.var_gram _)

private theorem beta_fixed (F dF : DifferentialLayer.Defo A)
    (h : Cell.linBeta F dF = 0) :
    DifferentialLayer.beta (FirstVariation.both F dF : DifferentialLayer.Defo
      (FirstVariation.Tgt A)) = FirstVariation.both (DifferentialLayer.beta F) 0 :=
  FirstVariation.stereo_ext (Cell.base_beta _)
    ((Cell.var_beta _).trans h)

private theorem det_pair (F dF : DifferentialLayer.Mat3 A)
    (g : F.det = 1) (h : (dF * F.adjugate).trace = 0) :
    (FirstVariation.both F dF : DifferentialLayer.Mat3 (FirstVariation.Tgt A)).det = 1 :=
  FirstVariation.stereo_ext ((FirstVariation.base_det _).trans g)
    ((FirstVariation.var_det _).trans ((trace_mul_comm _ _).trans h))

private theorem revert_lag [Algebra ℚ A] {c : DifferentialLayer.Cell A}
    (l : c.Laws) {F : DifferentialLayer.Defo A}
      {v m : DifferentialLayer.Vec A} {x z : DifferentialLayer.State A}
    (hd : (c.frozen.km v).det = 1)
    (hx : (Cell.fromLag c) F v z = x)
    (hz : (Cell.lagOp c) F v z = (m, 0))
    (hv : c.avg ∘ x.1 = 0) (hp : c.avg x.2 = 0) :
    c.lin F v 0 0 m x = 0 := by
  have osc0 : c.osc 0 = 0 := by simp [Cell.osc]
  have osc : c.osc ∘ (0 : DifferentialLayer.Vec A) = 0 := funext fun _ => osc0
  rw [← hx, (Cell.lag_identity c F v l hd).lin, hz, hx]
  simp [hp, hv, osc0, osc]

private theorem revert_pair [Algebra ℚ A] {c : DifferentialLayer.Cell A}
    (l : c.Laws) {F : DifferentialLayer.Defo (FirstVariation.Tgt A)}
      {v m : DifferentialLayer.Vec (FirstVariation.Tgt A)} {x y : DifferentialLayer.State A} {z}
    (hd : (c.dual.frozen.km v).det = 1)
    (hx : (Cell.fromLag c.dual) F v z = FirstVariation.both x y)
    (hz : (Cell.lagOp c.dual) F v z = (m, 0))
    (a : DifferentialLayer.SPred (fun u => c.avg u = 0) x)
    (b : DifferentialLayer.SPred (fun u => c.avg u = 0) y) :
    c.dual.lin F v 0 0 m (FirstVariation.both x y) = 0 :=
  revert_lag l.dual hd hx hz
    (funext fun i => FirstVariation.stereo_ext (a.1 i) (b.1 i))
    (FirstVariation.stereo_ext a.2 b.2)

private theorem lag_pair (c : DifferentialLayer.Cell A)
    (G dG B : DifferentialLayer.Mat3 A) (u v : DifferentialLayer.State A) :
    DifferentialLayer.lagZ c.dual.b c.dual.prim (FirstVariation.both G dG)
      (FirstVariation.both B 0) (FirstVariation.both u v) =
      both (DifferentialLayer.lagZ c.b c.prim G B u)
        ((dG *ᵥ u.1, 0) + DifferentialLayer.lagZ c.b c.prim G B v) := by
  simp only [DifferentialLayer.lagZ, Prod.mk_add_mk]
  apply FirstVariation.stereo_ext
  · simp only [FirstVariation.base_pair, FirstVariation.base_sub, base_add,
      FirstVariation.base_mulVec, FirstVariation.base_fst, FirstVariation.base_trace,
      Cell.base_jacobian_b, FirstVariation.base_both]; rfl
  · simp only [FirstVariation.var_pair, FirstVariation.var_sub, var_add, FirstVariation.var_mulVec,
      FirstVariation.base_fst, FirstVariation.var_fst, FirstVariation.var_trace,
      Cell.var_jacobian_b, var_both, base_both, zero_mulVec, zero_add]
    rw [add_assoc, add_sub_assoc]
    rfl

end

namespace Reel

variable (d : Reel w J) [Params]

namespace Response

omit [Params] in
private theorem km_pair :
    d.cell.dual.frozen.km (FirstVariation.both d.v d.dv) = FirstVariation.both d.Q d.dQ := by
  rw [Cell.frozen_dual]
  exact FirstVariation.stereo_ext (Cell.base_km ..)
    (Cell.var_km ..)

variable {d} (h : d.Response)
include h

private theorem parent_pair :
    d.cell.dual.parent (FirstVariation.both d.pre d.dPre) = FirstVariation.both d.pre d.dPre :=
  FirstVariation.stereo_ext h.parent h.dParent

private theorem bias_pair :
    DifferentialLayer.gram (FirstVariation.both d.pre d.dPre) *ᵥ FirstVariation.both d.v d.dv +
      (1 / 2 : ℚ) • (DifferentialLayer.beta
        (FirstVariation.both d.pre d.dPre) *ᵥ d.cell.dual.h (FirstVariation.both d.v d.dv)) =
    both d.bias d.dBias := by
  rw [gram_pair, beta_fixed _ _ (h.facts.varies _).beta]
  apply FirstVariation.stereo_ext <;>
    simp only [FirstVariation.base_add, var_add, FirstVariation.base_mulVec,
      FirstVariation.var_mulVec, FirstVariation.base_rat_smul, FirstVariation.var_rat_smul,
      Cell.base_h, Cell.var_h,
        base_both, var_both, zero_mulVec, zero_add] <;> rfl

private theorem record_pair (u v) :
    (Cell.fromLag d.cell.dual) (FirstVariation.both d.pre d.dPre)
      (FirstVariation.both d.v d.dv) (FirstVariation.both u v) =
      both (d.record u) (d.kick u + d.record v) := by
  simp only [h.record]
  simp only [Cell.fromLag, km_pair, Cell.lagGradient, h.parent_pair, h.bias_pair]
  apply FirstVariation.stereo_ext
  · simp only [FirstVariation.base_pair, base_add, FirstVariation.base_mulVec,
      FirstVariation.base_fst, FirstVariation.base_snd, Cell.base_jacobian_b,
      Cell.base_h, FirstVariation.base_dot, FirstVariation.base_both]
  · simp only [FirstVariation.var_pair, var_add, FirstVariation.var_mulVec,
      FirstVariation.base_mulVec, FirstVariation.var_fst,
      FirstVariation.var_snd, FirstVariation.base_fst,
      Cell.var_jacobian_b, Cell.base_jacobian_b,
        Cell.var_h, Cell.base_h, FirstVariation.var_dot, var_both,
      base_both, add_dotProduct, kick, Prod.mk_add_mk]
    exact Prod.ext (add_add_add_comm ..) (by dsimp only; abel)

end Response

namespace Paid

variable {σ d} (h : d.Paid σ)
include h

private theorem child_pair :
    d.cell.dual.fChild (FirstVariation.both d.pre d.dPre) (FirstVariation.both d.v d.dv) =
      both d.post d.dPost :=
  FirstVariation.stereo_ext
    ((Cell.base_fChild ..).trans (h.center.child _))
    ((Cell.var_fChild ..).trans (h.earlyOK.child _))

private theorem det :
    (d.cell.dual.frozen.km (FirstVariation.both d.v d.dv)).det = 1 := by
  have g (j) : (FirstVariation.both (d.b.F j)
    (d.early.F j) : DifferentialLayer.Defo (FirstVariation.Tgt w.Sym)).1.det = 1 :=
    det_pair _ _ (h.center.det j) (h.facts.varies j).trace
  have a : (FirstVariation.both d.pre d.dPre : DifferentialLayer.Defo
    (FirstVariation.Tgt w.Sym)).1.det = 1 := g _
  have b : (FirstVariation.both d.post d.dPost : DifferentialLayer.Defo
    (FirstVariation.Tgt w.Sym)).1.det = 1 := g _
  rw [← h.child_pair] at b
  simpa only [Cell.fChild, h.parent_pair, det_mul, a, one_mul] using b

private theorem op :
    (Cell.lagOp d.cell.dual) (FirstVariation.both d.pre d.dPre)
      (FirstVariation.both d.v d.dv) (FirstVariation.both d.seedZ d.driveZ) =
      (FirstVariation.both d.setup.seed.cov d.setup.pulse, 0) := by
  rw [Cell.lagOp, h.child_pair, gram_pair, beta_fixed _ _ (h.facts.varies _).beta,
    lag_pair]
  change FirstVariation.both (d.lag d.seedZ) ((d.changeG *ᵥ d.seedZ.1, 0) + d.lag d.driveZ) = _
  rw [h.lag_seed, h.lag_drive, Prod.mk_add_mk, add_sub_cancel, add_zero]
  rfl

theorem equation :
    d.cell.dual.lin (FirstVariation.both d.pre d.dPre) (FirstVariation.both d.v d.dv) 0 0
      (FirstVariation.both d.setup.seed.cov d.setup.pulse)
        (FirstVariation.both d.setup.seed.state d.fast.X) = 0 := by
  refine revert_pair (h.ok.laws _) h.det ?_ h.op
    ⟨fun i => h.silence (h.writes.1 i), h.silence h.writes.2⟩
    ⟨fun i => h.silence (h.wave_single.1 i), h.silence h.wave_single.2⟩
  rw [h.record_pair, d.record_seed]
  rfl

end Paid
end Reel

end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
