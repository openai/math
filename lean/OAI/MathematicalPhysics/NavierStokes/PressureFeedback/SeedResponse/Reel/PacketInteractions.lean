module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Packet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.FastPrice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare

/-!
# Interacting packets

Apply the stress identity in the chart, then return to cell
coordinates. Everything here works with two arbitrary packets;
at the end of the day we'll apply this to the writing wave
and the leading amplified response.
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

open FirstVariation Stress
namespace Reel

variable [Params]

namespace Packet
variable {d : Reel w J} (a b : d.Packet)

/-- The correction in shear frame and back in the final cell. -/
abbrev echo := d.layer.echo a.ray b.ray

def mix := DifferentialLayer.rotate d.R (a.echo b)

/-! ## Support

In particular this gives us the remaining condition of
`echo_ok` (that even the mixed correction is supported
where skew has axial kernel).
-/

theorem darkSecond : d.DarkV (d.layer.second a.ray b.ray) := by
  intro i
  have head : d.Dark (d.layer.head a.ray b.ray i) :=
    ((a.darkF.mul_right _).sub (a.darkLaunch.mul_right _)).mul_right _
  have flux : d.Dark (d.layer.flux a.ray b.ray i) :=
    ((a.darkU i).mul_right _).add (a.darkB.mul_left _) |>.add ((a.darkB.mul_right _).mul_left _)
  have osc {x} (k : d.Dark x) : d.Dark (d.cell.osc x) := by
    rw [Cell.osc, a.valid.avg]; exact k.sub k.avgX.avgY
  rw [Layer.second, a.valid.dy]
  exact (osc head.avgX).add flux.avgX.dY

private theorem shadeJac (h : d.Valid) {v} (k : d.DarkV v) :
    DifferentialLayer.MPred d.Dark (DifferentialLayer.jacobian d.layer.c.b v) := by
  intro i j
  change d.Dark ((Cell.frame d.cell d.R).b j (v i))
  rw [Cell.frame_b_apply]
  exact Seat.Dark.sum _ fun _ => ((k i).grad h.layout _).mul_left _

omit [Params] in
private theorem half {v : DifferentialLayer.Vec w.Sym} (k : d.DarkV v) : d.DarkV ((1 / 2 : ℚ) • v) :=
  fun i => by
    change d.Dark ((1 / 2 : ℚ) • v i)
    rw [Algebra.smul_def]
    exact (k i).mul_left _

theorem darkCov : d.DarkV (d.layer.cov a.ray b.ray) :=
  have lin {v} (k : d.DarkV v) : d.DarkV (d.layer.c.fcLin d.layer.g d.layer.B v) :=
    (k.act _).add (k.prim.act _)
  have left {v} (k : d.DarkV v) (u) : d.DarkV (d.layer.c.fcQuad d.layer.g d.layer.B v u) :=
    fun i => by
      rw [Cell.fcQuad, mulVec, dotProduct]
      apply Seat.Dark.sum
      exact fun j => (shadeJac a.valid k.prim j i).mul_right _
  have right (v) {u} (k : d.DarkV u) : d.DarkV (d.layer.c.fcQuad d.layer.g d.layer.B v u) :=
    ((k.act _).add (half (k.prim.act _))).act _
  have s := a.darkSecond b
  ((lin s).add ((left s _).add (left a.dark _))).add
    ((left b.dark _).add (right _ s))

theorem darkMix : DifferentialLayer.SPred d.Dark (a.mix b) :=
  ⟨(a.darkSecond b).act _, (a.darkCov b 1).avgX.antiY⟩

theorem ok : d.layer.EchoOK a.ray b.ray :=
  a.valid.regular.echo_ok a.sol b.sol fun i j =>
    mul_zero_of a.valid ((a.darkSecond b).prim j) (fun l x => a.valid.axis_B l x i)

theorem quiet : DifferentialLayer.SPred d.quiet (a.mix b) :=
  have q := (a.ok b).quiet
  have g : DifferentialLayer.VPred d.quiet (a.echo b).1 := fun i => congrFun q.1 i
  ⟨a.valid.quiet.mulVec a.valid.R_quiet g, q.2⟩

/-! ## Mixed equation

For the equation and for the stress, read off the variation
at a medium where the entrance deformation does not vary,
but all the velocities get varied (over dual numbers). The
second packet supplies the variation in the background shear,
and the mixed correction gives the variation in the solution
wave from the first packet.
-/

private theorem back :
    DifferentialLayer.rotate (FirstVariation.both d.S 0)
      (FirstVariation.both (d.record a.z) (a.mix b)) =
      (FirstVariation.both a.state (a.echo b) : DifferentialLayer.State
        (FirstVariation.Tgt w.Sym)) := by
  rw [Cell.rotate_both, ← a.restore, mix, DifferentialLayer.rotate_rotate,
    a.valid.sr, DifferentialLayer.rotate_one]

private theorem background :
    FirstVariation.both d.S 0 *ᵥ FirstVariation.both d.v (d.record a.z).1 =
      (FirstVariation.both d.layer.v a.velocity : DifferentialLayer.Vec
        (FirstVariation.Tgt w.Sym)) := by
  rw [Cell.mulVec_both, ← a.vel]; rfl

private theorem toneRotate (h : d.Valid) (X : DifferentialLayer.State w.Sym)
    (e : d.layer.mean ∘ X.1 = 0 ∧ d.layer.mean X.2 = 0) :
    DifferentialLayer.SPred (tone d.X) (DifferentialLayer.rotate d.Sᵀ X) := by
  refine ⟨fun i => ?_, e.2⟩
  change A.avg d.X (∑ j, d.S j i * X.1 j) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [(h.S_quiet j i).avg_mul, show A.avg d.X (X.1 j) = 0 from congrFun e.1 j, mul_zero]

/-- The mixed equation in cell coordinates: the variation's residual
has zero probe average. -/
theorem cross (m) :
    DifferentialLayer.SPred (tone d.X) (FirstVariation.var (d.cell.dual.lin
      (FirstVariation.both d.pre 0)
        (FirstVariation.both d.v (d.record b.z).1) 0 0 (FirstVariation.both m 0)
      (FirstVariation.both (d.record a.z) (a.mix b)))) := by
  rw [a.valid.frame.dual.lin_frame]
  · rw [Cell.dual_frame, Cell.frameDefo_both, b.background, a.back,
      Cell.transpose_both, Cell.transpose_both, Cell.mulVec_both, mulVec_zero, Cell.var_rotate]
    exact toneRotate a.valid _ ((a.ok b).solves _)
  · rw [a.back]
    exact FirstVariation.stereo_ext a.avg (a.ok b).noMean

/-! ## Mixed stress -/

/-- Layer packet as a velocity-contour pair. -/
def field : DifferentialLayer.State w.Sym := (a.z.1, a.f)

/-- Correction for nonzero launch contours. -/
def negative := (A.start a.f * A.start b.f) • d.ground

def profile := d.portrait a.field b.field - a.negative b

private theorem head :
    d.layer.F.1 *ᵥ d.layer.head a.ray b.ray =
      (a.f * b.f - A.start a.f * A.start b.f) • d.bend := by
  rw [Layer.head]
  rw [show d.layer.launch a.ray = _ from a.launch_eq,
    show d.layer.launch b.ray = _ from b.launch_eq,
    a.valid.curve, mulVec_smul, a.valid.layer_F]
  rfl

theorem push :
    d.layer.push (d.layer.profile a.ray b.ray) =
      (a.profile b).map d.cell.avg := by
  have sh : d.layer.F.1 *ᵥ d.layer.v = d.shear := a.valid.layer_F _
  rw [Layer.push, a.valid.regular.push_avg, Layer.profile, mul_add, add_mul,
    Layer.conj_odot, Layer.conj_odot, a.head, sh]
  change (DifferentialLayer.odot (_ *ᵥ a.U) (_ *ᵥ b.U) + _).map _ = _
  rw [a.slip, b.slip, profile, portrait, DifferentialLayer.odot_smul, sub_smul, ← add_sub_assoc]; rfl

/-- Exact outgoing stress. -/
theorem stress :
    FirstVariation.var (d.cell.dual.linStress (FirstVariation.both d.pre 0)
      (FirstVariation.both d.v (d.record b.z).1)
      0 0 (FirstVariation.both (d.record a.z).1 (a.mix b).1)) = (a.profile b).map d.cell.avg := by
  have e : FirstVariation.both d.S 0 *ᵥ FirstVariation.both (d.record a.z).1 (a.mix b).1 =
      (FirstVariation.both a.velocity (a.echo b).1 : DifferentialLayer.Vec
        (FirstVariation.Tgt w.Sym)) := congrArg Prod.fst (a.back b)
  rw [a.valid.frame.dual.stress_frame, Cell.dual_frame, Cell.frameDefo_both, b.background, e,
    ← a.push]
  exact (a.ok b).stress

end Packet
end Reel

/-!
## Charging the interaction

We specify a fee condition just in terms of each packet
and its log weight. The resulting correction pays
the sum of those weights, up to a fixed toll.
No further structure (like the two rays having specific
time behavior) enters into this local bookkeeping.
-/

open Real (exp)

namespace Reel

variable [p : Params] {d : Reel w J}

namespace Valid

private theorem axes_cost {x y u v : DifferentialLayer.Vec w.Sym}
    (hx : Tube 1 0 x) (hy : Tube 1 0 y) (hu : Tube 1 0 u) (hv : Tube 1 0 v) :
    Tube 2 0 (complete x y u v) :=
  complete_pred (P := fun x => Tube 1 0 x) (Q := fun x => Tube 2 0 x) Tube.pad
    (fun a b c t => ((a.mul b).drop_left.sub (c.mul t).drop_left :))
    hx.val hy.val hu.val hv.val

variable [Separated p] (h : d.Valid)
include h

theorem axis_cost {k} (e : d.s.slot k = Fin.last J) : Tube 1 0 (d.axis k) :=
  fun i => Tube.of_pocket (Pocket.single (((h.axis e).cost i).trans
    (Real.exp_le_exp.mpr (by separate))))

theorem R_cost : Tube 2 0 d.R :=
  (axes_cost (h.axis_cost h.slotX) (h.axis_cost h.slotY) (h.wave_cost _) (h.wave_cost _)).tr

theorem S_cost : Tube 2 0 d.S :=
  axes_cost (h.wave_cost _) (h.wave_cost _) (h.axis_cost h.slotX) (h.axis_cost h.slotY)

theorem layerR_cost : Tube 7 0 d.layer.R := by
  rw [h.layerR]; exact ((h.S_cost.mat h.Q_cost).drop_left.mat h.R_cost).drop_left

theorem layerV_cost : Tube 3 0 d.layer.v :=
  (h.S_cost.act h.v_cost).drop_left

theorem g_cost : Tube 6 0 d.layer.g := by
  rw [d.layer_g]; exact ((h.R_cost.tr.mat h.metric_cost).drop_left.mat h.R_cost).drop_left

theorem B_cost : Tube 6 0 d.layer.B := by
  rw [d.layer_B]; exact ((h.R_cost.tr.mat h.beta_cost).drop_left.mat h.R_cost).drop_left

variable {n m : ℕ} {s t : Weight} {u v : DifferentialLayer.Vec w.Sym} {x : w.Sym}

theorem dy_cost (g : Tube n s x) (hs : A.GoodWeight w.box s) :
    Tube (n + 1) s (d.layer.dy x) := by
  rw [h.dy]; exact h.angle g hs _

omit [Separated p] in
theorem osc_cost (g : Tube n s x) : Tube n s (d.layer.c.osc x) := by
  change Tube n s (x - d.cell.avg x)
  rw [h.avg, sub_eq_add_neg]; exact g.add_same (((g.mean _).mean _).neg)

theorem lin_cost (g : Tube n s u) (hs : A.GoodWeight w.box s) :
    Tube (6 + n) s (d.layer.c.fcLin d.layer.g d.layer.B u) :=
  (h.g_cost.act g).drop_left.add_same (h.B_cost.act (g.primitive hs)).drop_left

theorem quad_cost (g : Tube n s u) (hs : A.GoodWeight w.box s)
    (k : Tube m t v) (ht : A.GoodWeight w.box t) :
    Tube (n + 2 + 2 + (6 + m)) (s + t) (d.layer.c.fcQuad d.layer.g d.layer.B u v) := by
  have a : Tube (n + 2 + 2) s (DifferentialLayer.jacobian d.layer.c.b (d.layer.c.h u)) := by
    rw [layer, Cell.frame, Cell.jac_basis]
    exact ((h.jac_cost (g.primitive hs) hs).mat h.R_cost).drop_right
  exact a.tr.act ((h.g_cost.act k).drop_left.add_same
    (halfVec (h.B_cost.act (k.primitive ht))).drop_left)

end Valid

namespace Packet

structure Fee (a : d.Packet) (s : Weight) : Prop where
  nice : A.GoodWeight w.box s
  z : Tube 7 s a.z
  f : Tube 7 s a.ray.f

namespace Fee

variable [Separated p] {a b : d.Packet} {s t}
    (g : a.Fee s) (k : b.Fee t)
include g

theorem velocity : Tube 15 s (d.layer.w a.ray) := by
  change Tube _ _ a.velocity
  rw [a.vel]
  exact (a.valid.S_cost.act (a.valid.record_cost g.z g.nice).vel).drop_left

theorem past : Tube 9 s a.ray.z.1 :=
  (a.valid.S_cost.act g.z.vel).drop_left

theorem U : Tube 16 s a.U :=
  (a.valid.layerR_cost.act g.past).drop_left

theorem displacement : Tube 9 s (d.layer.b a.ray) :=
  (g.past.val 1).prim g.nice

theorem launch : Tube 9 s a.launch := (g.f.sub g.displacement :)

include k

theorem head : Tube 23 (s + t) (d.layer.head a.ray b.ray) := by
  intro i
  have v := a.valid
  have c := v.dy_cost (v.dy_cost (v.layerV_cost.val i) .zero) .zero
  exact ((((g.f.mul k.f).sub (g.launch.mul k.launch)).mul c).drop_right :)

theorem flux (i) : Tube 25 (s + t) (d.layer.flux a.ray b.ray i) :=
  ((((g.U.val i).mul k.displacement).add_same ((k.U.val i).mul g.displacement).swap).add
    ((a.valid.dy_cost (a.valid.layerV_cost.val i) .zero).mul
      (g.displacement.mul k.displacement)).drop_left :)

theorem second : Tube 26 (s + t) (d.layer.second a.ray b.ray) := fun i =>
  ((a.valid.osc_cost (((g.head k).val i).mean d.X)).add
    (a.valid.dy_cost ((g.flux k i).mean d.X) (g.nice.add k.nice)) :)

theorem cov : Tube 40 (s + t) (d.layer.cov a.ray b.ray) :=
  have v := a.valid
  have n := g.nice.add k.nice
  have u := g.second k
  have p := v.layerV_cost
  (((v.lin_cost u n).add
    ((v.quad_cost u n p .zero).drop_right.add
      (v.quad_cost g.velocity g.nice k.velocity k.nice))).add
    ((v.quad_cost k.velocity k.nice g.velocity g.nice).swap.add
      (v.quad_cost p .zero u n).drop_left) :)

omit g k [Separated p] in
private theorem anti {n f} {x : w.Sym} (h : Tube n f x) (e : w.OK) (i) :
    Tube n f (w.anti i x) :=
  e.amp_anti h.box i

theorem mix : Tube 40 (s + t) (a.mix b) :=
  ((a.valid.R_cost.act (g.second k)).drop_left.pair
    (anti (((g.cov k).val 1).mean d.X) a.valid.world d.Y) :)

end Fee
end Packet
end Reel
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
