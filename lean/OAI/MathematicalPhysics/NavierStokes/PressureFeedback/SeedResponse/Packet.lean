module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponseFrame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Record
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stress.SeedResponseStress
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.BasicFacts

/-!
# Packet reduction to a one-shear layer

The frame change, applied to a packet of play data, will
put it in the form for the second-order stress identity.
We transfer the geometry and play conditions needed,
including the contour/curl equation.

## The final cell is a regular stress layer

Use the static chart with its axial direction. Besides the frame
covariance and the facts about single-angle averages, we need that
the shear has no normal component everywhere, not just on the
active support; this follows from det and normalization (`pure`).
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

open Stress

namespace Reel

variable (d : Reel w J) [Params]

/-- The final cell in shear coordinates. -/
def layer : Layer w.Sym where
  c := Cell.frame d.cell d.R
  F := Cell.frameDefo d.R d.pre
  v := d.S *ᵥ d.v
  mean := A.avg d.X
  anti := w.anti d.Y

namespace Valid
variable {d} (h : d.Valid)
include h

/-- In alignments here, `daAngle` denotes differentiation in
the phase-angle variable in cycle units (i.e., already including
the parameter for the box period). -/
theorem axes (a) : DifferentialLayer.grad d.layer.c.b a = ![w.daAngle d.X a, w.daAngle d.Y a, 0] := by
  have g : DifferentialLayer.grad d.cell.b a = d.Sᵀ *ᵥ ![w.daAngle d.X a, w.daAngle d.Y a, 0] := by
    funext i
    change (d.s.cell _).b i a = _
    rw [h.layout.grad, mulVec, dotProduct, Fin.sum_univ_three]
    rw [show (![w.daAngle d.X a, w.daAngle d.Y a, 0]) 2 = 0 from rfl, mul_zero, add_zero]
    rfl
  rw [layer, Cell.frame, Cell.grad_basis, g, mulVec_mulVec, ← transpose_mul,
    h.sr, transpose_one, one_mulVec]

theorem dx : d.layer.dx = w.daAngle d.X := by
  ext a : 1; exact congrFun (h.axes a) 0

theorem dy : d.layer.dy = w.daAngle d.Y := by
  ext a : 1; exact congrFun (h.axes a) 1

theorem noAxis (a) : d.layer.c.b 2 a = 0 := congrFun (h.axes a) 2

private theorem indep {k a} : A.Indep k a ↔ w.daAngle k a = 0 := by
  refine ⟨daAngle_indep, fun ha => Eq.symm ?_⟩
  rw [← sub_eq_zero, ← A.osc_eq, ← h.world.anti_da, ha, map_zero]

theorem quiet_iff {a} : d.quiet a ↔ d.layer.dx a = 0 := by
  rw [h.dx]; exact h.indep

theorem layerV : DifferentialLayer.VPred d.quiet d.layer.v := h.quiet.mulVec h.S_quiet h.v

theorem layerR : d.layer.R = d.S * d.Q * d.R := h.frame.km_frame _

theorem volume : d.layer.R.det = 1 := (h.frame.det_frame _).trans h.detQ

theorem avgV : d.cell.avg ∘ d.v = 0 :=
  ((h.laws.frozen.pack_zero_iff (mean := d.cell.avg ∘ d.v)
    (fun _ => h.laws.slow_avg _) _ _ _).mp (h.center.zero _)).1

theorem avg_v (i) : d.cell.avg (d.layer.v i) = 0 := by
  have e := Cell.Laws.avg_mulVec h.laws h.frame.slowS d.v
  rw [h.avgV, mulVec_zero] at e; exact congrFun e i

/-- Normal displacement has zero both-phase average; also both
phase derivatives zero. The second derivative direction uses
volume preservation by the unseeded shear. -/
theorem pure : d.layer.v 1 = 0 := by
  let u i := d.cell.prim (d.layer.v i)
  have x i : d.quiet (u i) := (h.layerV i).prim
  have j i : d.layer.c.b 0 (u i) = 0 := h.quiet_iff.mp (x i)
  have k : (1 + DifferentialLayer.jacobian d.layer.c.b u).det = 1 := h.volume
  simp [det_fin_three, DifferentialLayer.jacobian_apply, j, h.noAxis] at k
  have y : A.Indep d.Y (u 1) := h.indep.mpr (by rw [← h.dy]; exact k)
  have t : d.cell.avg (u 1) = u 1 := by rw [h.avg, x, y]
  unfold u at t
  rw [← h.laws.prim_avg, h.avg_v, map_zero] at t
  rw [← h.laws.dt_prim (d.layer.v 1), ← t, map_zero]

theorem avg_mean (a) : d.cell.avg (A.avg d.X a) = d.cell.avg a := by
  rw [h.avg, A.indep_avg d.X a, h.avg]

theorem regular : d.layer.Regular where
  laws := h.frame.valid
  noAxis := h.noAxis
  dx_mean _ := h.quiet_iff.mp (A.indep_avg ..)
  mean_dx a := by
    change A.avg d.X _ = _
    rw [h.dx, ← (Curved.daAngle _).avg, daAngle_indep (A.indep_avg ..)]
  mean_of k := h.quiet_iff.mpr k
  mean_mul k := (h.quiet_iff.mpr k).avg_mul
  avg_mean := h.avg_mean
  dy_mean := by rw [h.dy]; exact (Curved.daAngle _).avg _
  dt_mean := A.dt_avg _
  prim_mean := A.prim_avg _
  dx_anti a := h.quiet_iff.mp
    ((A.indep_const ..).mul ((A.indep_avg d.X a).anti d.Y))
  dy_anti a := by
    rw [h.dy]
    change w.daAngle d.Y (w.anti d.Y (A.avg d.X a)) = _ - d.cell.avg (A.avg d.X a)
    rw [h.world.da_anti, h.avg_mean, h.avg]
    rfl
  avg_anti _ := Score.slot_anti_zero h.slotY _
  slow := (h.frame.parent d.pre).trans (by rw [h.parent]; rfl)
  pure_y := h.pure
  dx_v i := h.quiet_iff.mp (h.layerV i)
  avg_v := h.avg_v

end Valid
end Reel

/-!
## Comparing the dual frame on the box to the frames of the lines

On a live line they are aligned in just the right sense:
the wave covectors are the first two dual legs of the triad,
the first up to a frequency factor. Thus we can transfer
covectors perpendicular to the axial direction, reading off
their two plane components.
-/

section

variable [Params]

/-- Compare shear labels in the cell and at a Line. -/
structure Aligned (T : GramTriple) (S R : AsymptoticMatrix3) : Prop where
  valid : T.Valid
  x : S 0 = ShearAmplifier.probe • T.kx
  y : S 1 = T.ky
  rs : R * S = 1

namespace Aligned

variable {T : GramTriple} {S R : AsymptoticMatrix3} (h : Aligned T S R)
include h

private theorem split (u v) :
    u ⬝ᵥ v = ShearAmplifier.probe * (T.kx ⬝ᵥ u) * (Rᵀ *ᵥ v) 0 +
      (T.ky ⬝ᵥ u) * (Rᵀ *ᵥ v) 1 +
      (S 2 ⬝ᵥ u) * (Rᵀ *ᵥ v) 2 := by
  calc
    _ = (S *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ v) := by
      rw [dotProduct_transpose_mulVec, mulVec_mulVec, h.rs, one_mulVec, dotProduct_comm]
    _ = _ := by
      rw [dotProduct, Fin.sum_univ_three]
      change (S 0 ⬝ᵥ u) * _ + (S 1 ⬝ᵥ u) * _ + (S 2 ⬝ᵥ u) * _ = _
      rw [h.x, h.y, smul_dotProduct, smul_eq_mul]

private theorem d (v) : T.d ⬝ᵥ v = (S 2 ⬝ᵥ T.d) * (Rᵀ *ᵥ v) 2 := by
  rw [h.split]; simp [GramTriple.kx_d, GramTriple.ky_d]

theorem axial {v} (g : T.d ⬝ᵥ v = 0) : (Rᵀ *ᵥ v) 2 = 0 := by
  have e := h.valid.kd_d
  rw [dotProduct_comm, h.d] at e
  rw [h.d] at g
  exact (mul_eq_zero.mp g).resolve_left (left_ne_zero_of_mul_eq_one e)

theorem plane {v} (g : (Rᵀ *ᵥ v) 2 = 0) :
    ShearAmplifier.probe * (Rᵀ *ᵥ v) 0 = T.x ⬝ᵥ v ∧ (Rᵀ *ᵥ v) 1 = T.y ⬝ᵥ v := by
  rw [h.split T.x v, h.split T.y v, g, h.valid.kx_x, h.valid.ky_y, T.kx_y, T.ky_x]
  simp

end Aligned

theorem Reel.Valid.aligned {d : Reel w J} (h : d.Valid) {z : d.Run} (l : z.Live) (x) :
    Aligned (d.film z.q).tri (z.readM x d.S) (z.readM x d.R) where
  valid := (h.look l).valid
  x := h.screen.wx _ l x
  y := h.screen.wy _ l x
  rs := by
    rw [← z.mul, h.rs]
    exact A.mat_one (w.here (z.pt x))

end

/-!
## Axial geometry along live lines

Carrying across shear slope, curvature, and axial constraints.
This is where we change to the reciprocal frame in interpreting
the vorticity derivative that appears in the line contour relation.
-/

namespace Reel

variable (d : Reel w J) [Params]

/-- Pull a physical covector back through the entrance deformation. -/
abbrev pull (v) := d.Rᵀ *ᵥ d.pre.1ᵀ *ᵥ v

theorem layer_g : d.layer.g = d.Rᵀ * DifferentialLayer.gram d.pre * d.R := Cell.gram_frame ..
theorem layer_B : d.layer.B = d.Rᵀ * DifferentialLayer.beta d.pre * d.R := Cell.beta_frame ..

omit [Params] in
theorem axial_transpose (z : d.Run) (x) (F) {v} (h : z.readM x (DifferentialLayer.beta F) *ᵥ v = 0) :
    (z.readM x (DifferentialLayer.beta F))ᵀ *ᵥ v = 0 := by
  have e : (DifferentialLayer.beta F)ᵀ = -DifferentialLayer.beta F := by simp [DifferentialLayer.beta]
  have k : (z.readM x (DifferentialLayer.beta F))ᵀ = -z.readM x (DifferentialLayer.beta F) := by
    rw [← z.tr, e]; rfl
  rw [k, neg_mulVec, h, neg_zero]

namespace Valid

omit [Scale] [Params] in
private theorem push {A : Type} [CommRing A]
    (D : DifferentialLayer.Der A) {M : DifferentialLayer.Mat3 A}
    (g : ∀ i j, D (M i j) = 0) (v) : D ∘ (M *ᵥ v) = M *ᵥ (D ∘ v) := by
  rw [DifferentialLayer.der_mulVec, show M.map D = 0 from Matrix.ext g, zero_mulVec, zero_add]

variable {d} (h : d.Valid)
include h

-- Differentiate, then pull back; or vice versa.
theorem curve : d.layer.curve = d.S *ᵥ d.curvature := by
  have g i j := daAngle_indep ((h.S i j).indep d.Y)
  change d.layer.dy ∘ d.layer.dy ∘ (d.S *ᵥ d.v) = _
  rw [h.dy, push _ g, push _ g]

theorem layer_F (v) : d.layer.F.1 *ᵥ d.S *ᵥ v = d.pre.1 *ᵥ v := by
  change (d.pre.1 * d.R) *ᵥ _ = _
  rw [mulVec_mulVec, mul_assoc, h.rs, mul_one]

theorem pull (v) :
    d.pull (d.pre.1 *ᵥ v) = d.layer.g *ᵥ d.S *ᵥ v := by
  rw [d.layer_g, DifferentialLayer.gram, mulVec_mulVec, mul_assoc _ d.R, h.rs, mul_one]
  rw [Reel.pull, mulVec_mulVec v, mulVec_mulVec]

theorem slope : d.layer.dy ∘ d.pull d.shear = d.layer.slope := by
  rw [Reel.shear, h.pull, push _ h.regular.dy_g]; rfl

theorem second : d.layer.dy ∘ d.layer.slope = d.pull d.bend := by
  rw [Layer.slope, Reel.bend, h.pull, push _ h.regular.dy_g, ← h.curve]; rfl

private theorem dy_null {a} (k : ∀ {z : d.Run}, z.Live → ∀ x, z.read x a = 0)
    {z : d.Run} (l : z.Live) (x) : z.read x (d.layer.dy a) = 0 := by
  have g := z.dY a x
  have e y : (z.atY y).read x a = 0 := @k (z.atY y) l x
  simp only [e] at g
  rw [h.dy]; exact g.unique (hasDerivAt_const _ _)

variable {z : d.Run} (l : z.Live)
include l

/-- On live lines the shear is perpendicular to the axis,
throughout the Y-angle, so remains perpendicular upon differentiation. -/
theorem shear2 (x) : z.read x (d.pull d.shear 2) = 0 := by
  change z.readV x (d.pull d.shear) 2 = _
  rw [Reel.pull, z.act, z.act, z.tr, z.tr, z.sameM x h.pre.1, h.showV l]
  apply (h.aligned l x).axial
  rw [dotProduct_transpose_mulVec, dotProduct_comm]
  exact (h.look l).v_axis

theorem slope2 (x) : z.read x (d.layer.slope 2) = 0 := by
  rw [← h.slope]; exact h.dy_null h.shear2 l x

theorem slope2' (x) : z.read x (d.layer.dy (d.layer.slope 2)) = 0 :=
  h.dy_null h.slope2 l x

/-- The first component scales by the probe factor. -/
theorem edge (x) :
    ShearAmplifier.probe * z.read x d.layer.edge = (d.film z.q).edge z.t z.y := by
  have b : z.readV x (d.layer.dy ∘ d.layer.slope) =
      (z.readM x d.R)ᵀ *ᵥ (z.readM 0 d.pre.1)ᵀ *ᵥ (d.film z.q).v'' z.t z.y := by
    rw [h.second, Reel.pull, z.act, z.act, z.tr, z.tr, z.sameM x h.pre.1, h.showBend l]
  have ax : z.readV x (d.layer.dy ∘ d.layer.slope) 2 = 0 := h.slope2' l x
  rw [b] at ax
  change _ * z.readV x (d.layer.dy ∘ d.layer.slope) 0 = _
  rw [b, ((h.aligned l x).plane ax).1, dotProduct_transpose_mulVec,
    dotProduct_comm, (h.look l).edge]

/-- Skew at entrance has axial kernel. -/
theorem axis_B (x i) : z.read x (d.layer.B 2 i) = 0 := by
  change z.readM x d.layer.B 2 i = _
  rw [d.layer_B, z.mul, z.mul, z.tr, z.sameM x h.beta, mul_assoc]
  change ((z.readM x d.R)ᵀ *ᵥ z.readM 0 (DifferentialLayer.beta d.pre) *ᵥ (z.readM x d.R)ᵀ i) 2 = _
  have e : z.readM 0 (DifferentialLayer.beta d.pre) *ᵥ (d.film z.q).tri.d = 0 := (h.look l).pre_axis
  apply (h.aligned l x).axial
  rw [← dotProduct_transpose_mulVec, d.axial_transpose _ _ _ e, dotProduct_zero]

/-- Same for skew at exit (in the line's frame). -/
theorem kernel_B :
    ((d.film z.q).B z.t z.y)ᵀ *ᵥ (d.film z.q).tri.d = 0 := by
  have k := h.screen.skew z l 0
  rw [← k]
  exact d.axial_transpose _ _ _ (k.symm ▸ (h.look l).B_axis)

end Valid

/-!
## Reading a recording as a stress-layer ray

A particular choice of recorded strikes (`Take`), ready for
interaction with another. This brings played waves, and also the
contour element of the wave and its launch, exactly into the
algebraic setting: all fields on the box, no more visit parameter.
-/

/-- A recording in the reel. -/
structure Packet where
  z : DifferentialLayer.State w.Sym
  f : w.Sym
  lag : Venue I → Lag
  g : Venue I → TY 𝓒
  valid : d.Valid
  take : d.Take d.film z f lag g

namespace Packet

variable {d} (a : d.Packet)

/-- Ray as seen in the layer frame. -/
def ray : Stress.Ray w.Sym := ⟨DifferentialLayer.rotate d.S a.z, a.f⟩

abbrev p := d.layer.p a.ray

abbrev b := d.layer.b a.ray

abbrev state := Cell.fromLag d.layer.c d.layer.F d.layer.v a.ray.z

abbrev velocity := d.layer.w a.ray

abbrev launch := d.layer.launch a.ray

abbrev U := d.layer.U a.ray

/-- Convert slip to parcel velocity in either frame. -/
theorem restore : a.state = DifferentialLayer.rotate d.S (d.record a.z) :=
  a.valid.frame.fromLag_frame ..

theorem vel : a.velocity = d.S *ᵥ (d.record a.z).1 :=
  congrArg Prod.fst a.restore

private theorem postF (h : d.Valid) : d.layer.F.1 * d.layer.R = d.post.1 * d.R := by
  rw [h.product, h.layerR]
  change (d.pre.1 * d.R) * _ = _
  simp only [mul_assoc, ← mul_assoc d.R d.S, h.rs, one_mul]

/-- Wave slip pulled to physical space. -/
theorem slip : d.layer.F.1 *ᵥ a.U = d.post.1 *ᵥ a.z.1 := by
  change _ *ᵥ d.layer.R *ᵥ d.S *ᵥ _ = _
  rw [mulVec_mulVec, postF a.valid, mulVec_mulVec, mul_assoc, a.valid.rs, mul_one]

/-- The momentum using the exit Gram. -/
theorem momentum : a.p = d.Rᵀ *ᵥ d.G *ᵥ a.z.1 := by
  change (d.layer.Rᵀ * (d.layer.F.1ᵀ * d.layer.F.1) * d.layer.R) *ᵥ _ = _
  rw [← mul_assoc _ d.layer.F.1ᵀ, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [← transpose_mul, postF a.valid, transpose_mul]
  change _ *ᵥ d.layer.F.1 *ᵥ a.U = _
  rw [a.slip, ← mulVec_mulVec, mulVec_mulVec a.z.1]; rfl

-- Divergence already follows by playing a beat around a live line.
theorem div : d.layer.dx (a.ray.z.1 0) + d.layer.dy (a.ray.z.1 1) = 0 := by
  have e := a.take.divergence a.valid.screen Seat.Dark.zero (fun u l => by
    obtain ⟨_, s⟩ := a.take.strike u l
    simp only [map_one, one_mul]
    exact ⟨_, _, s.toBeat, Visit.Note.zero⟩)
  rw [a.valid.layout.divergence] at e
  rw [a.valid.dx, a.valid.dy]; exact e

/-! ### Support -/

theorem single : d.SingleV a.velocity := by
  have k : d.SingleV (d.record a.z).1 := (a.valid.record_single a.take.toClip).1
  rw [a.vel]; exact k.act a.valid.S_quiet

theorem avg : d.layer.c.avg ∘ a.velocity = 0 :=
  funext fun i => a.valid.silence (a.single i)

theorem dark : d.DarkV a.velocity := fun i => (a.single i).dark

theorem shade : d.DarkV a.ray.z.1 :=
  Seat.DarkV.act a.take.dark.1 _

theorem darkB : d.Dark a.b := (a.shade 1).prim

theorem darkF : d.Dark a.ray.f := a.take.darkContour

theorem darkP : d.DarkV a.p := a.shade.act _

theorem darkU : d.DarkV a.U := a.shade.act _

theorem darkH : d.DarkV (d.layer.h a.ray) := a.dark.prim

theorem darkLaunch : d.Dark a.launch := a.darkF.sub a.darkB

/-! ### Launch

The contour minus the y displacement is the contour at launch.
This is just the strike contour rule; the y-row of the change
of basis is already the right covector on live lines.
-/

private theorem bNote {u : d.Run} (l : u.Live) :
    u.Note 1 a.b (dot (d.film u.q).tri.ky (displace (a.lag u.q) w.start u.t u.y)) := by
  change u.Note 1 ((Cell.frame d.cell d.R).h (d.S *ᵥ a.z.1) 1) _
  rw [a.valid.frame.displacement]
  exact (a.take.chord u).dot (a.valid.screen.wy u l)

theorem launch_eq : a.launch = A.start a.f := by
  refine a.darkLaunch.ext a.darkF.start a.valid.layout.toOpen fun u l x => ?_
  obtain ⟨_, s⟩ := a.take.strike u l
  have g := (a.take.contour u).sub (a.bNote l) x
  rw [s.contour, sub_sub_cancel] at g
  rw [u.start, a.take.contour]
  exact g

end Packet
end Reel

/-! ## Ray curl and axial conditions -/

section

/-- In fact the axial projection of the momentum equation
already names the axial projection of `p`. Our launches
are perpendicular to that direction. -/
theorem Stage.Strike.axial [Params] {s : Stage} {a t y z m f g}
    (h : s.Strike a t y z m f g) (v : s.tri.d 2 = 0)
    (k : (s.B t y)ᵀ *ᵥ s.tri.d = 0) :
    dot s.tri.d (s.p z t y) = 0 := by
  obtain ⟨_, _, e⟩ := h.eqn
  have q : dot s.tri.d (Pi.single 2 m) = 0 := by simp [dot, cVec_apply, v]
  have n (u) : dot 0 u = 0 := by simp [dot]
  have x : s.tri.d ⬝ᵥ s.tri.kx = 0 := by rw [dotProduct_comm, s.tri.kx_d]
  have y : s.tri.d ⬝ᵥ s.tri.ky = 0 := by rw [dotProduct_comm, s.tri.ky_d]
  simpa only [dot_add, dot_act, k, n, add_zero, q, dot_mul,
    dot_cVec, x, y, map_zero, mul_zero] using congrArg (dot s.tri.d) e

end

namespace Reel.Packet
variable [Params] {d : Reel w J} (a : d.Packet)

section
variable {u : d.Run} (l : u.Live)
include l

/-- Take the amplitude relation for momentum back into
the final cell, and then read it in the layer chart. -/
private theorem plane :
    (∀ x, u.read x (a.p 2) = 0) ∧
    u.Note 1 (ShearAmplifier.probe • a.p 0)
      (dot (d.film u.q).tri.x ((d.film u.q).p (a.lag u.q) u.t u.y)) ∧
    u.Note 1 (a.p 1)
      (dot (d.film u.q).tri.y ((d.film u.q).p (a.lag u.q) u.t u.y)) := by
  obtain ⟨_, s⟩ := a.take.strike u l
  have axe := s.axial (a.valid.look l).perp (a.valid.kernel_B l)
  have c : u.Chord 1 (d.G *ᵥ a.z.1) ((d.film u.q).p (a.lag u.q) u.t u.y) :=
    (a.take.plays u).1.act (a.valid.screen.gram u l)
  have e x : u.readV x a.p =
      (u.readM x d.R)ᵀ *ᵥ u.readV x (d.G *ᵥ a.z.1) := by rw [a.momentum, u.act, u.tr]
  -- Use alignment both for zero axial component and to
  -- identify both remaining components of p.
  have q x := a.valid.aligned l x
  have ax x := (q x).axial ((c.hear x _).trans (by rw [axe, map_zero]))
  refine ⟨fun x => (congrFun (e x) 2).trans (ax x), fun x => ?_, fun x => ?_⟩
  · rw [map_smul, smul_eq_mul, ← c.hear]
    change _ * u.readV x a.p 0 = _
    rw [e]; exact ((q x).plane (ax x)).1
  · exact (congrFun (e x) 1).trans (((q x).plane (ax x)).2.trans (c.hear x _))

/-- Curl readout along a live line. -/
private theorem liveCurl (x) :
    u.read x (w.daAngle d.Y (a.p 0)) =
      u.read x (w.daAngle d.X (a.p 1) - d.layer.edge * a.f) := by
  obtain ⟨_, s⟩ := a.take.strike u l
  -- On one side, differentiate the readout of probe * p₀ along y.
  have y := Visit.Note.dY (z := u)
    (fun b => (a.plane (u := u.atY b) l).2.1) s.curl
  -- On the other, read the x derivative (frequency conversion)
  -- and edge times contour. Work with a factor of probe.
  have z := (a.plane l).2.2.dX.smul ShearAmplifier.probe
  rw [Algebra.smul_def _ (_ : 𝓒), Seat.Clip.pitch, map_one, one_mul] at z
  have b x : u.read x (ShearAmplifier.probe • d.layer.edge) = (d.film u.q).edge u.t u.y := by
    rw [map_smul, smul_eq_mul, a.valid.edge l]
  have t := z.sub ((a.take.contour u).mul b)
  have e := (y x).trans (t x).symm
  -- The amplitudes are equal, so now cancel the probe factor.
  have m : w.daAngle d.Y (ShearAmplifier.probe • a.p 0) =
    ShearAmplifier.probe • w.daAngle d.Y (a.p 0) := by
    change w.daAngle d.Y (A.const _ * _) = _
    rw [DifferentialLayer.der_mul, daAngle_indep (A.indep_const ..), zero_mul, zero_add]
    rfl
  rw [m, smul_mul_assoc, ← smul_sub, map_smul, map_smul] at e
  exact mul_left_cancel₀ ShearAmplifier.probe_pos.ne' e

end

theorem mul_zero_of (h : d.Valid) {x y} (s : d.Dark y)
    (k : ∀ {u : d.Run}, u.Live → ∀ t, u.read t x = 0) :
    x * y = 0 := by
  refine (s.mul_left _).ext Seat.Dark.zero h.layout.toOpen fun u l t => ?_
  rw [map_mul, map_zero, k l, zero_mul]

/-- All hypotheses on the individual wave for the stress identity.
Identities along live lines suffice, since every term is itself dark. -/
theorem sol : d.layer.Sol a.ray where
  div := a.div
  perp := (a.darkP 2).ext Seat.Dark.zero a.valid.layout.toOpen fun _ l x =>
    ((a.plane l).1 x).trans (map_zero _).symm
  curl := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, a.valid.dx, a.valid.dy]
    exact (a.darkP 0).dY.ext ((a.darkP 1).dX.sub (a.darkF.mul_left _)) a.valid.layout.toOpen
      fun _ => a.liveCurl
  axial i j := mul_zero_of a.valid (a.darkH j) (fun l x => a.valid.axis_B l x i)
  slope := mul_zero_of a.valid a.darkB a.valid.slope2
  slope' := mul_zero_of a.valid a.darkB a.valid.slope2'

end Reel.Packet
end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
