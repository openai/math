module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.DirectSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Price
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MotionInProfileCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TransportUniquenessOnStrip
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake
open Analysis.AsymptoticField Set Ride TrigonometricField
open scoped FastPack

variable [Scale]

/-! ## Interface -/

section

structure Reference where
  kit : Kit Qpkt
  run : Run Qpkt

namespace Reference

variable (r : Reference)

abbrev x := Kit.play r.kit
abbrev y := Run.play r.run

structure Good : Prop where
  solution : ∃ M, Ride.Good false .narrow M r.kit r.run
  real_kit : r.kit.All (fun f => star f = f)
  real_run : r.run.All (fun f => star f = f)
  short_u : Short r.run.du
  short_v : Short r.run.dv
  y_u : Qpkt.YRate r.run.du
  y_v : Qpkt.YRate r.run.dv

variable {r}

theorem Good.free (h : r.Good) : Ride.Free r.kit :=
  let ⟨_, g⟩ := h.solution; g.ready.old.toFree

theorem Good.free_x (h : r.Good) : Ride.Free r.x := h.free.play

end Reference

abbrev radius := Real.exp (-500)
abbrev output := Real.exp (-300)
abbrev radiusZ := Real.exp (-0.5 * Ex.P)

variable [Challenge]

/-- Allow larger far-speed discrepancies just for the standalone model. -/
def range (z : 𝓡) : ℝ :=
  if Challenge.goal = .narrow ∧ Real.exp (0.95 * Ex.P) < ‖z‖ then
    Real.exp (0.35 * Ex.P)
  else 1

abbrev Boost (w : Width) (f : PhysQ) (u : Compact.Coord → Wt) (a : ℝ) :=
  TrainScale w f u (fun p => a * range (Frame.z p))

abbrev Allow (w : Width) (f : PhysQ) (a : ℝ) := Boost w f pWeight a

/-- Ball of perturbations. Large vertical offsets in the old geometry are
irrelevant: only derivatives of `Z₀` enter the kit equations.
We assume the axial slope tiny to allow also a varying far speed. -/
structure Small (w : Width) (x : Kit PhysQ) : Prop where
  b : Allow w x.b₀ radius
  v : TrainBound w x.v₀ pWeight radius
  m : TrainBound w x.m₀ pWeight radius
  Y : TrainBound w x.Y₀ pWeight radius
  Z : Train w x.Z₀
  Zt : TrainBound w (dt x.Z₀) pWeight radius
  Zz : TrainBound w (dz x.Z₀) pWeight radiusZ
  Za : TrainBound w (PhysQ.da x.Z₀) pWeight radius
  Zq : TrainBound w (Grid.damp * PhysQ.dq x.Z₀) pWeight radius
  dY : TrainBound w x.dY pWeight radius
  fz : TrainBound w x.fz pWeight radius
  fa : TrainBound w x.fa pWeight radius
  fm : TrainBound w x.fm pWeight radius

structure Near (w : Width) (r : Reference) (x : Kit PhysQ) : Prop where
  change : Small w (x - r.x)
  dY : Silent x.dY
  fz : Silent x.fz
  fa : Silent x.fa
  fm : Silent x.fm

def flux (x : Kit PhysQ) (y : Run PhysQ) := x.m y * x.u y - x.m₀ * x.u₀

abbrev Bound (w : Width) (R : ℝ) (f : PhysQ) := TrainBound w f pWeight R

structure Success (w : Width) (r : Reference) (x : Kit PhysQ) (y : Run PhysQ) : Prop where
  equation : x.residual y = 0
  silent : y.All Silent
  change : (y - r.y).All (Bound w output)
  bound : y.All (Bound w 1)
  rr : Bound w 1 (x.rr y)
  rr_change : Bound w output (x.rr y - r.x.rr r.y)
  old_rr : Bound w output x.rr₀

def Quiet (w : Width) : Set PhysQ :=
  {f | Train w f ∧ Silent f}

/-- Candidate solution: we only test that its perturbation from the reference
belongs to an appropriate ball, not whether it solves the equation. -/
def Candidate (w : Width) (r : Reference) (y : Run PhysQ) : Prop :=
  (y - r.y).All (· ∈ Quiet w) ∧ ‖y - r.y‖ ≤ Real.exp (-100)

/-- Particle motion defined by data and solution. -/
def motion (x : Kit PhysQ) (y : Run PhysQ) : Motion :=
  ((x.u y, x.v y), x.w y, x.m y)

omit [Challenge] in
theorem rig_motion {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E] [IsUltrametricDist E]
    {x : E → Kit PhysQ} {y : E → Run PhysQ} {s}
    (hx : RigOn x s) (hy : RigOn y s) :
    RigOn (fun t => motion (x t) (y t)) s :=
  ((Kit.rig_u hx hy).prodMk (Kit.rig_v hx hy)).prodMk
    ((Kit.rig_w hx hy).prodMk (Kit.rig_m hx hy))

abbrev Conj (f g : PhysQ) := star f = g

abbrev Agrees (f g : PhysQ) :=
  EqOn f g (physQ.dom ∩ Column front)

class Factory where
  run : Reference → Kit PhysQ → Run PhysQ

export Factory (run)

class Law [Factory] : Prop where
  solves (w : World) {r : Reference} (hr : r.Good) {x} (hx : Near w.width r x) :
    Success w.width r x (run r x)
  flux (w : World) {r : Reference} (hr : r.Good) {x} (hx : Near w.width r x)
    (hm : Challenge.goal = .narrow → x.fm = 0) :
    Bound w.width 1 (flux x (run r x))
  real (w : World) {r : Reference} (hr : r.Good) {x} (hx : Near w.width r x)
    (hre : Kit.Rel Conj Conj x x) :
    star (motion x (run r x)) = motion x (run r x) ∧
    star (x.rr (run r x)) = x.rr (run r x)
  rig (w : World) {r : Reference} (hr : r.Good) : RigOn (run r) {x | Near w.width r x}
  unique (w : World) {r : Reference} (hr : r.Good) {x} (hx : Near w.width r x)
    {y} (hy : Candidate w.width r y) (he : x.residual y = 0) : run r x = y
  front (w : World) {r : Reference} (hr : r.Good) {x} (hx : Near w.width r x)
    {y} (hy : Candidate w.width r y) (he : (x.residual y).All (Agrees 0)) :
    Run.Rel Agrees Agrees (run r x) y

/-! ## Scalar transport -/

def Reference.motion (r : Reference) : Motion := Wake.motion r.x r.y

/-- Motions close to the reference in the output norm. Used with good
references; the conditional form lets us factor through intermediate
cases without carrying the proof of goodness there. -/
structure Carried (w : Width) (r : Reference) (l : Motion) : Prop where
  u : r.Good → Allow w (l.u - r.motion.u) output
  v : r.Good → Bound w output (l.v - r.motion.v)
  w : r.Good → Bound w output (l.w - r.motion.w)

/-- Retarded inverse on silent trains. We get the same analytic dependence
across all solutions near any one reference. -/
structure Inverse (w : Width) (r : Reference) (spin : Bool)
    (F : Motion × PhysQ → PhysQ) : Prop where
  solves {l f} : Carried w r l → f ∈ Quiet w → l.op spin (F (l, f)) = f
  quiet {l f} : Carried w r l → f ∈ Quiet w → F (l, f) ∈ Quiet w
  norm {l f} : Carried w r l → f ∈ Quiet w → ‖F (l, f)‖ ≤ ‖emissionTimescale‖ * ‖f‖
  bound {l f R} : Carried w r l → Silent f → Bound w R f →
    Bound w (‖emissionTimescale‖ * R) (F (l, f))
  real {l f} : Carried w r l → f ∈ Quiet w → star l = l → star f = f →
    star (F (l, f)) = F (l, f)
  front {l f} : Carried w r l → f ∈ Quiet w → Agrees f 0 → Agrees (F (l, f)) 0
  rig : RigOn F ({l | Carried w r l} ×ˢ Quiet w)

def charge (z : 𝓡) := max ‖B‖ (zSpan z)

abbrev cutback := Real.exp (-0.001)

class TransportLaw : Prop where
  retarded (w : World) {r : Reference} (hr : r.Good) (spin) :
    ∃ F, Inverse w.width r spin F
  divergence (w : World) {r : Reference} (hr : r.Good) {l}
    (hl : Carried w.width r l) (p) (hp : p ∈ physQ.dom) :
    ‖l.div p‖ ≤ cutback / charge (Frame.z p)
  unique (w : World) {r : Reference} (hr : r.Good) {l f}
    (hl : Carried w.width r l) (hf : f ∈ Quiet w.width) (he : l.D f = 0) : f = 0
  mass (w : World) {r : Reference} (hr : r.Good) {l f}
    (hl : Carried w.width r l) (hf : f ∈ Quiet w.width)
    (he : l.D f + l.div * f = 0) : f = 0

end

/-! ## Growth and fare algebra -/

variable {w : Width} {f g : PhysQ} {a b : ℝ}

section
open Compact
variable [Challenge] {u : Coord → Wt}

theorem one_le_range (z) : 1 ≤ range z := by
  unfold range
  split
  · tfast
  · exact le_rfl

lemma range_pos (z) : 0 < range z := one_pos.trans_le (one_le_range z)

namespace Boost

lemma up (hf : Boost w f u a) (h : a ≤ b) : Boost w f u b :=
  hf.mono fun _ _ => mul_le_mul_of_nonneg_right h (range_pos _).le

lemma of_bound (hf : TrainBound w f u a) : Boost w f u a :=
  TrainScale.mono hf fun _ _ => le_mul_of_one_le_right hf.nonneg (one_le_range _)

lemma nonneg (hf : Boost w f u a) : 0 ≤ a := by
  obtain ⟨x, hx⟩ := physQ.nonempty
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf.bound x hx)) (range_pos _)

lemma coarse (hf : Boost w f u a) :
    TrainBound w f u (a * Real.exp (0.35 * Ex.P)) :=
  hf.mono fun _ _ => mul_le_mul_of_nonneg_left (by
    unfold range
    split
    · exact le_rfl
    · tfast) hf.nonneg

lemma add_same (hf : Boost w f u a) (hg : Boost w g u a) : Boost w (f + g) u a :=
  (hf.add hg).mono fun _ _ => max_le le_rfl le_rfl

lemma mul_bound (hf : Boost w f u a) (hg : TrainBound w g u b) : Boost w (f * g) u (a * b) :=
  (hf.mul hg).mono fun _ _ => (mul_right_comm ..).le

lemma bound_mul (hf : TrainBound w f u a) (hg : Boost w g u b) : Boost w (f * g) u (a * b) :=
  (TrainScale.mul hf hg).mono fun _ _ => (mul_assoc ..).symm.le

lemma base (hf : Boost w f u a) (h : Challenge.goal = .wide) :
    TrainBound w f u a :=
  hf.mono fun _ _ => by simp [range, h]

end Boost

end

/-- Fare ticket: multiply the price by the axial weight. This
costs at most `‖T‖` (see `Fare.of_bound`), but cheaper when we have
pointwise decay in the wake. -/
abbrev Fare (w : Width) (f : PhysQ) (u : Compact.Coord → Wt) (a : ℝ) :=
  TrainScale w f u (fun p => a / charge (Frame.z p))

section
variable {u : Compact.Coord → Wt}

lemma charge_one (z) : 1 ≤ charge z :=
  le_max_of_le_right (one_le_zSpan z)

lemma charge_pos (z) : 0 < charge z :=
  one_pos.trans_le (charge_one z)

lemma charge_emissionTimescale (z) : charge z ≤ ‖emissionTimescale‖ :=
  max_le (by tfast) (min_le_left ..)

namespace Fare

lemma up (hf : Fare w f u a) (h : a ≤ b) : Fare w f u b :=
  hf.mono fun _ _ => div_le_div_of_nonneg_right h (charge_pos _).le

lemma of_bound (hf : TrainBound w f u a) : Fare w f u (a * ‖emissionTimescale‖) :=
  TrainScale.mono hf fun _ _ =>
    (le_div_iff₀ (charge_pos _)).mpr
      (mul_le_mul_of_nonneg_left (charge_emissionTimescale _) hf.nonneg)

lemma nonneg (hf : Fare w f u a) : 0 ≤ a := by
  obtain ⟨x, hx⟩ := physQ.nonempty
  have := (le_div_iff₀ (charge_pos _)).mp ((norm_nonneg _).trans (hf.bound x hx))
  simpa using this

lemma trainBound (hf : Fare w f u a) : TrainBound w f u a :=
  hf.mono fun _ _ => div_le_self hf.nonneg (charge_one _)

theorem closed (w u a) : IsClosed {f | Fare w f u a} := TrainScale.closed ..

lemma zero : Fare w 0 u 0 := by
  simpa using of_bound (TrainBound.zero (u := u) (w := w))

lemma add_same (hf : Fare w f u a) (hg : Fare w g u a) : Fare w (f + g) u a :=
  (hf.add hg).mono fun _ _ => max_le le_rfl le_rfl

lemma sub_same (hf : Fare w f u a) (hg : Fare w g u a) : Fare w (f - g) u a :=
  (hf.sub hg).mono fun _ _ => max_le le_rfl le_rfl

lemma add (hf : Fare w f u a) (hg : Fare w g u b) : Fare w (f + g) u (max a b) :=
  (hf.up (le_max_left ..)).add_same (hg.up (le_max_right ..))

lemma mul_bound (hf : Fare w f u a) (hg : TrainBound w g u b) : Fare w (f * g) u (a * b) :=
  (hf.mul hg).mono fun _ _ => (div_mul_eq_mul_div ..).le

lemma bound_mul (hf : TrainBound w f u a) (hg : Fare w g u b) : Fare w (f * g) u (a * b) :=
  (TrainScale.mul hf hg).mono fun _ _ => (mul_div_assoc ..).symm.le

lemma smul (hf : Fare w f u a) (c : 𝓒) : Fare w (c • f) u (‖c‖ * a) :=
  (TrainScale.smul hf c).mono fun _ _ => (mul_div_assoc ..).symm.le

lemma rsmul (hf : Fare w f u a) (c : 𝓡) : Fare w (c • f) u (‖c‖ * a) := by
  simpa using hf.smul (algebraMap 𝓡 𝓒 c)

end Fare

open Compact HarmonicTransfer.Frame

lemma damp_fare (w) : Fare w Grid.damp pWeight 1 := by
  apply compact_damp.scale
  intro x hx
  apply Packet.WAt.single
  · rw [Wt.zero_label, Cost.eval_const, one_mul, one_div]
    exact (norm_damp_apply hx).trans (inv_anti₀ (charge_pos _)
      (max_le (le_max_left ..) (min_le_of_right_le (max_le
        (le_max_of_le_left (by tfast)) (le_max_right ..)))))
  · have hh := div_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one) (charge_pos (z x)).le
    exact ⟨hh, hh, hh⟩

end

/-! ## Basic estimates -/

variable {r : Reference}

lemma play_star {f : Qpkt} (hf : star f = f) : star f.playQ = f.playQ :=
  deckQ.play_real hf

lemma speed_eq {p} (hp : p ∈ physQ.dom) :
    Grid.speed (R := PhysQ) p = (p.2 : 𝓒) := by
  rw [Grid.speed_PhysQ, Compact.speed, Packet.playQ_single _ hp]
  exact Compact.speedFld_apply (deckQ.dom hp)

lemma speed_real : star (Grid.speed : PhysQ) = Grid.speed := play_star Compact.star_speed
lemma damp_real : star (Grid.damp : PhysQ) = Grid.damp := play_star Compact.star_damp
lemma pitch_real : star (Grid.pitch : PhysQ) = Grid.pitch := play_star Compact.star_pitch

lemma damp_nonneg (x) (hx : x ∈ physQ.dom) :
    0 ≤ cre ((Grid.damp : PhysQ) x) := by
  obtain ⟨d, hd, h⟩ := Compact.damp_nonneg (deckQ.dom hx)
  rw [Grid.damp_PhysQ, Compact.damp, Packet.playQ_single _ hx, h, cre_ofReal]
  exact hd

lemma damp_support {p} (hp : p ∈ physQ.dom) (hd : Grid.damp (R := PhysQ) p ≠ 0) :
    Bw ≤ Frame.z p ∧ ‖Frame.z p‖ ≤ ‖emissionTimescale‖ ^ 2 ∧ p.2 ∈ Icc (3 / 4) (5 / 2) := by
  rw [Grid.damp_PhysQ, Compact.damp, Packet.playQ_single _ hp] at hd
  exact Compact.damp_support (deckQ.dom hp) hd

lemma damp_collar {p} (hp : p ∈ physQ.dom) (hr : p.2 ∈ qBand.rims) :
    Grid.damp (R := PhysQ) p = 0 := by
  by_contra hd
  have h := (damp_support hp hd).2.2
  rcases hr with hq | hq <;> rw [norm_sub_rev] at hq
  · exact (near_Icc (x := 1 / 2) h (lt_of_le_of_lt hq qBand.margin_lt)).1.not_ge (by norm_num)
  · exact (near_Icc (x := 4) h (lt_of_le_of_lt hq qBand.margin_lt)).2.not_ge (by norm_num)

namespace Reference.Good
variable (hr : r.Good)
include hr

lemma b₀ : r.x.b₀ = 0 := hr.free_x.rest
lemma v₀ : r.x.v₀ = 0 := hr.free_x.still
lemma Z₀ : r.x.Z₀ = 0 := hr.free_x.center
lemma u₀ : r.x.u₀ = Grid.speed := hr.free_x.u₀_eq
lemma u : r.motion.u = Grid.speed + r.y.du := hr.free_x.u_eq _
lemma v : r.motion.v = r.y.dv := hr.free_x.v_eq _

end Reference.Good

lemma loosen {u r} (w) (hf : TrainScale .narrow f u r) : TrainScale w f u r :=
  match w with
  | .narrow => hf
  | .wide => hf.wide

lemma train_any (w) (hf : Train .narrow f) : Train w f :=
  match w with
  | .narrow => hf
  | .wide => hf.wide

lemma twice {u} : TrainBound w 2 u 1 := by
  rw [show (2 : PhysQ) = 1 + 1 by ring]
  exact TrainBound.one.add_same TrainBound.one

lemma zero_bound {u} (ha : 0 ≤ a) : TrainBound w 0 u a :=
  TrainBound.zero.mono ha

variable [Challenge]

lemma Small.zero : Small w 0 := by
  have z : Bound w radius 0 := zero_bound (by tfast)
  refine ⟨Boost.of_bound z, z, z, z, Train.zero, ?_, ?_, ?_, ?_, z, z, z, z⟩
  all_goals rw [show Kit.Z₀ (R := PhysQ) 0 = 0 by rfl, map_zero]
  · exact z
  · exact zero_bound (by tfast)
  · exact z
  · rwa [mul_zero]

lemma Small.train {x} (hx : Small w x) : x.All (Train w) :=
  ⟨hx.b.train, hx.v.train, hx.m.train, hx.Y.train, hx.Z, hx.dY.train,
   hx.fz.train, hx.fa.train, hx.fm.train⟩

structure Estimates (w : Width) (x : Kit PhysQ) : Prop where
  train : x.All (Train w)
  b₀ : Allow w x.b₀ radius
  u₀ : Allow w x.u₀ 1
  v₀ : Bound w radius x.v₀
  m₀ : Bound w 1 x.m₀
  dY : Bound w (Real.exp (-0.42)) x.dY
  Y₀ : Bound w (Real.exp (-0.3)) (2 * x.Y₀ - 1)
  Y : Bound w (Real.exp (-0.3)) (2 * x.Y - 1)

namespace Facts
open Packet

section
omit [Challenge]

lemma speed (w) : Bound w 1 Grid.speed :=
  Compact.compact_speed.trainBound ((Compact.over_speed _ _).mono (by cost_le))

lemma pitch (w) : Bound w 1 Grid.pitch :=
  Compact.compact_pitch.trainBound ((Compact.over_pitch _ _).mono (by cost_le))

lemma damp (w) : Bound w 1 Grid.damp :=
  (damp_fare w).trainBound

private lemma recover {R} (h1 : Bound w R (f - g)) (h2 : Bound w R g) : Bound w R f := by
  simpa only [sub_add_cancel] using h1.add_same h2

lemma du (hr : r.Good) (w) : Bound w (Real.exp (-0.28)) r.y.du := by
  obtain ⟨_, h⟩ := hr.solution
  exact loosen w (h.sym.du.scale fun x hx =>
    (h.du.bound _ x hx (mem_zPatch_self _)).mono (by cost_le))

lemma dv (hr : r.Good) (w) : Bound w (Real.exp (-0.28)) r.y.dv := by
  obtain ⟨_, h⟩ := hr.solution
  exact loosen w (h.sym.dv.scale fun x hx =>
    (h.dv.bound _ x hx (mem_zPatch_self _)).mono (by cost_le))

lemma cruise (hr : r.Good) : r.motion.Cruise where
  u := by
    rw [hr.u, star_add, speed_real]
    exact congrArg (_ + ·) (play_star hr.real_run.du)
  v := by rw [hr.v]; exact play_star hr.real_run.dv
  w := by
    have hu : star r.y.du = r.y.du := play_star hr.real_run.du
    have hv : star r.y.dv = r.y.dv := play_star hr.real_run.dv
    change star (r.x.w r.y) = _
    rw [Kit.w, star_mul', star_add, star_mul', star_mul', damp_real, speed_real, pitch_real, hu, hv]
    rfl
  collar p hp he := by
    change r.x.w r.y p = _
    rw [Kit.w, TrigonometricField.mul_apply, damp_collar hp he, zero_mul]

lemma forward (hr : r.Good) : r.motion.Forward := by
  refine Motion.forward_near (f := Grid.speed) (fun p hp => ?_) ?_
  · rw [speed_eq hp, cre_ofReal]
    exact ⟨qBand.pos hp.2, norm_of_mem_qBand hp.2⟩
  · rw [hr.u, add_sub_cancel_left]
    exact (du hr .narrow).norm.trans_lt (by tfast)

private lemma y₀ (hr : r.Good) (w) : Bound w (Real.exp (-0.3)) (2 * r.x.Y₀ - 1) := by
  obtain ⟨_, h⟩ := hr.solution
  have e : playQ (2 * r.kit.Y₀ - 1) = 2 * r.x.Y₀ - 1 := by
    rw [Kit.playQ_sub, Kit.playQ_mul, Kit.playQ_two]
    exact congrArg (_ - ·) deckQ.play_one
  rw [← e]
  have two : CompactSym .narrow 2 := by
    rw [show (2 : Qpkt) = 1 + 1 by ring]
    exact CompactSym.one.add CompactSym.one
  exact loosen w (((two.mul h.ready.sym.Y₀).sub CompactSym.one).trainBound
    (h.ready.old.Y.mono (by cost_le)))

end

lemma near (hr : r.Good) (w) : Near w r r.x := by
  obtain ⟨_, h⟩ := hr.solution
  exact ⟨by rw [sub_self]; exact Small.zero,
    h.ready.dY_silent.playQ, h.ready.fz_silent.playQ,
    h.ready.fa_silent.playQ, h.ready.fm_silent.playQ⟩

omit [Challenge] in
lemma success (hr : r.Good) (w) : Success w r r.x r.y := by
  obtain ⟨M, h⟩ := hr.solution
  have y := near_unit h.ready.near
  refine
    { equation := h.residual_full
      silent := ⟨h.silent.du.playQ, h.silent.dv.playQ, h.silent.dm.playQ⟩
      change := by rw [sub_self]; constructor <;> exact zero_bound (by tfast)
      bound := ⟨(du hr w).mono (by tfast), (dv hr w).mono (by tfast), ?_⟩
      rr := ?_
      rr_change := by rw [sub_self]; exact zero_bound (by tfast)
      old_rr := by rw [hr.free_x.rr₀_zero]; exact zero_bound (by tfast) }
  · apply loosen w (h.sym.dm.scale _)
    intro x hx
    refine (h.dm.bound _ _ x hx (mem_qPatch_self _)).mono ?_
    cost_le [h.ready.budget.nonneg x.2, h.ready.budget.le_one x.2]
  · change Bound _ _ ((Kit.play _).rr _)
    rw [← r.kit.play_rr r.run y]
    apply loosen w (h.rr_sym.scale _)
    intro x hx
    exact (h.rr.bound _ x hx (mem_zPatch_self _)).mono (by cost_le)

private lemma trainX {x} (hx : Near w r x) (hr : r.Good) : x.All (Train w) := by
  have a := hx.change.train
  obtain ⟨_, h⟩ := hr.solution
  have go {f : PhysQ} {g : Qpkt} (hf : Train w f) (hg : CompactSym .narrow g) :
      Train w (f + g.playQ) := hf.add (train_any w hg.train)
  have b := h.ready.sym
  rw [← sub_add_cancel x r.x]
  exact {
    b₀ := go a.b₀ b.b₀
    v₀ := go a.v₀ b.v₀
    m₀ := go a.m₀ b.m₀
    Y₀ := go a.Y₀ b.Y₀
    Z₀ := go a.Z₀ b.Z₀
    dY := go a.dY b.dY
    fz := go a.fz b.fz
    fa := go a.fa b.fa
    fm := go a.fm b.fm }

private lemma boosted {x} (hx : Near w r x) (hr : r.Good) : Allow w x.b₀ radius := by
  rw [← sub_zero x.b₀, ← hr.b₀]
  exact hx.change.b

lemma estimates {x} (hx : Near w r x) (hr : r.Good) : Estimates w x := by
  obtain ⟨M, h⟩ := hr.solution
  have hy : Bound w (Real.exp (-0.3)) (2 * x.Y₀ - 1) := by
    rw [show 2 * x.Y₀ - 1 = 2 * (x.Y₀ - r.x.Y₀) + (2 * r.x.Y₀ - 1) by ring]
    exact ((twice.mul hx.change.Y).mono (by tfast)).add_same (y₀ hr w)
  have hd : Bound w (Real.exp (-0.42)) x.dY := by
    apply recover (g := r.x.dY) (hx.change.dY.mono (by tfast))
    exact loosen w (h.ready.sym.dY.scale fun p hp =>
      (h.ready.area.bound _ p hp (mem_zPatch_self _)).mono (by cost_le))
  exact
    { train := trainX hx hr
      b₀ := boosted hx hr
      u₀ := (Boost.of_bound (speed w)).add_same ((boosted hx hr).up (by tfast))
      v₀ := by rw [← sub_zero x.v₀, ← hr.v₀]; exact hx.change.v
      m₀ := by
        apply recover (g := r.x.m₀) (hx.change.m.mono (by tfast))
        exact loosen w (h.ready.sym.m₀.scale fun p hp =>
          (h.ready.budget.m₀ _ _ p hp (mem_qPatch_self _)).mono (by
            cost_le [h.ready.budget.nonneg p.2, h.ready.budget.le_one p.2]))
      dY := hd
      Y₀ := hy
      Y := by
        rw [show 2 * x.Y - 1 = (2 * x.Y₀ - 1) + 2 * x.dY by unfold Kit.Y; ring]
        exact hy.add_same ((twice.mul hd).mono (by tfast)) }

end Facts

open Facts

omit [Challenge] in
private lemma run_drift (x : Kit PhysQ) {y : Run PhysQ} (hy : y.All (Bound w a)) :
    Bound w a (x.w y) :=
  ((damp w).mul (hy.du.add (((speed w).mul (pitch w)).mul hy.dv))).mono (by simp)

omit [Challenge] in
lemma Success.drift {x y} (hy : Success w r x y) : Bound w 1 (x.w y) :=
  run_drift x hy.bound

lemma Success.carried {x y} (hy : Success w r x y) (hx : Near w r x) :
    Carried w r (motion x y) where
  u hr := by
    change Allow _ (x.u y - _) _
    rw [hr.u, Kit.u, Kit.u₀, add_assoc, add_sub_add_left_eq_sub, add_sub_assoc]
    exact ((boosted hx hr).up (by tfast)).add_same (Boost.of_bound hy.change.du)
  v hr := by
    change Bound _ _ (x.v y - _)
    rw [hr.v, Kit.v, add_sub_assoc]
    exact ((estimates hx hr).v₀.mono (by tfast)).add_same hy.change.dv
  w _ := by
    change Bound _ _ (x.w y - r.x.w r.y)
    rw [Kit.w, Kit.w, ← mul_sub, add_sub_add_comm, ← mul_sub]
    exact run_drift x hy.change

namespace Reference.Good
export Facts (near success du dv cruise forward)
end Reference.Good

namespace Near
export Facts (estimates)
end Near

end HarmonicTransfer.Wake

end

end OAI.MathematicalPhysics.NavierStokes
