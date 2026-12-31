module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.HalfSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Image
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge

/-!
# Straight prediction and ellipse display

Formula kit for the half-flight proof. These are the well-conditioned parts
on compact neighborhoods of the references. Inputs:

* sticking data, energy, group, yaw-shifted spinor in local axes;
* ticket.

We distinguish later which data are synthetic and which come from the actual
processor convention. With one consistent set of inputs, the chart gives an
exact identity between the signal emitted from the look and what is expected
from the ticket.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half

open Geographic NC
open Filter Topology
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord
open scoped HalfChartCache

set_option maxSynthPendingDepth 3

variable {P : Problem}

@[expose] section

/-- Discrete part of the formula inputs: station and reflection. -/
abbrev Booth (P : Problem) := Option P.D.Ext × Bool
abbrev Booth.site (b : Booth P) := b.1
def Booth.sign (b : Booth P) := Match.parity b.2

/-- Continuous part. `w` has already absorbed the longitude offset; like
the ticket it is in local axes, whereas `spinor` includes rotation and
velocity similarity. Site data in own flight units; energy, triple spin
and apocenter quantities in own encounter units. -/
abbrev Kit (P : Problem) :=
  ((Mass P.D.Body × Y P.D.Ext P.D.d) × ℝ × Gr P.D.d × Spinor P.D.d) × Ticket P.D.d

-- Memoize structures on larger coordinate blocks.
namespace LaunchCache

scoped instance (D : Three.Dim) : FastBox (Args D) := inferInstance
scoped instance (P : Problem) : FastBox (Kit P) := inferInstance

end LaunchCache

end

open scoped LaunchCache

@[expose] section

namespace Kit

variable (s : Side) (b : Booth P) (k : Kit P)

abbrev m := k.1.1.1
abbrev y := k.1.1.2
abbrev e := k.1.2.1
abbrev g := k.1.2.2.1
abbrev w := k.1.2.2.2
abbrev v := k.2.1
abbrev label := k.2.2

def units := P.t.units k.m b.site k.y k.e

def spinor := (Real.sqrt k.g.sigma)⁻¹ • Spinor.mul (Spinor.cayley k.g.rot) k.w
def loc : Triple.Scale := ((k.units b).mass, (k.units b).speed / k.g.sigma)

def look := P.t.request k.m b.site s b.sign (k.loc b) k.w k.2
def dlook := fderiv ℝ (fun t => look s b (k.1, t)) k.2

/-- Signal by ballistic image of supplied look. Independent of ticket. -/
def emit (z : Look P.D.d) : Signal P.D :=
  (k.y, P.t.image k.m b.site s b.sign (k.units b) k.spinor z,
    Train.bindingOf (k.units b) z.speed)

def ell := Ell.put k.w.J k.v k.label
def vel := k.g.sigma • k.g.Q k.v
def ray : Ray P.D.d := (k.g.Q k.ell.1, k.g.sigma⁻¹ • k.g.Q k.ell.2)
def binding := P.t.bind k.m b.site k.y k.e k.vel

/-- Signal read directly from the ticket. -/
def expect : Signal P.D :=
  (k.y, (k.vel, k.ray), k.binding b)

def kin := Y.kinetic (Y.joined (P.t.sep k.m) b.site) k.y

structure Good : Prop where
  energy : k.e < k.kin b
  sigma : 0 < k.g.sigma
  book : P.t.Book k.m b.site s b.sign (k.loc b) k.w k.2
  front : 0 < ⟪axis _ 0, k.ray.1⟫

end Kit

end

namespace Kit

lemma orth (k : Kit P) : IsOrth k.g.Q := (isRot_cayleyRot P.D.hd _).isOrth

namespace Good

variable {s : Side} {b : Booth P} {k : Kit P} (h : k.Good s b)
include h

lemma mass : k.m.Pos := h.book.offered.mass

lemma binding_pos : 0 < k.binding b := P.t.bind_pos h.mass h.energy _

private lemma units_pos : (k.units b).Pos := P.t.units_pos h.mass h.energy

private lemma I : k.spinor.I = k.g.sigma⁻¹ * k.w.I := by
  rw [spinor, Spinor.I_smul, Spinor.I_mul P.D.hd, Spinor.dot_cayley P.D.hd,
    one_mul, inv_pow, Real.sq_sqrt h.sigma.le]

private lemma spinor_ne : k.spinor ≠ 0 :=
  smul_ne_zero (inv_pos.mpr (Real.sqrt_pos_of_pos h.sigma)).ne'
    (Spinor.mul_ne P.D.hd (Spinor.ne_zero_of_unit (Spinor.dot_cayley P.D.hd _))
      h.book.offered.spin)

private lemma frame : k.spinor.frame = k.g.Q * k.w.frame := by
  have hp := inv_pos.mpr (Real.sqrt_pos_of_pos h.sigma)
  rw [spinor, Spinor.frame_smul P.D.hd hp.ne', Spinor.frame_mul P.D.hd,
    Spinor.frame_cayley P.D.hd, Gr.Q]

private lemma scale : (k.units b).vel = k.g.sigma * (k.loc b).vel := by
  dsimp only [Triple.Scale.vel, loc, Triple.Scale.mass, Triple.Scale.speed]
  rw [← mul_div_assoc, mul_div_cancel₀ _ h.sigma.ne']

private lemma speed : (k.look s b).speed = P.t.speed k.m b.site k.y k.e k.vel := by
  change P.t.vSpeed k.m b.site (k.loc b) k.v = P.t.vSpeed k.m b.site (k.units b) k.vel
  rw [vel, Train.vSpeed, Train.vSpeed, h.scale, norm_smul, k.orth.norm_map,
    Real.norm_of_nonneg h.sigma.le, ← mul_assoc, mul_comm k.g.sigma (k.loc b).vel,
    ← div_div, div_mul_cancel₀ _ h.sigma.ne']

/-- The straight prediction is exactly consistent with the tickets. -/
lemma emit_eq : k.emit s b (k.look s b) = k.expect b := by
  rw [emit, h.speed, units, P.t.bindingOf_speed h.mass h.energy, ← units,
    P.t.image_rescale _ _ _ _ h.sigma h.scale h.I h.frame,
    look, h.book.image_request]
  rfl

lemma invertible : (k.dlook s b).IsInvertible := h.book.invertible

end Good

namespace Good

variable {s : Side} {b : Booth P} {k : Kit P} (h : k.Good s b)
include h

private lemma nc_units : NCAt (units b) k := by
  unfold units m y e
  nc [h.mass]
  exact h.energy

private lemma nc_loc : NCAt (loc b) k := by
  unfold loc Triple.Scale.mass Triple.Scale.speed Gr.sigma g
  nc [h.nc_units, h.sigma.ne']

omit h in
lemma nc_sign {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    (x : E) (b : Booth P) :
    NCAt (fun _ => b.sign) x := by
  unfold Booth.sign Match.parity
  cases b.2 <;> dsimp only <;> nc

lemma nc_look : NCAt (look s b) k := by
  unfold look m w
  nc [nc_sign k b, h.nc_loc, h.book]

lemma nc_ray : NCAt ray k := by
  have ie : NCAt ell k := by
    unfold ell w v label
    nc [P.D.hd, h.book.offered.spin, h.book.velocity, h.book.transverse]
  unfold ray Gr.Q Gr.sigma Gr.rot g
  nc [P.D.hd, h.sigma.ne']

lemma nc_expect : NCAt (expect b) k := by
  have iv : NCAt vel k := by
    unfold vel Gr.Q Gr.sigma Gr.rot g v
    nc [P.D.hd]
  unfold expect binding m y e
  nc [h.nc_ray, h.mass]

private lemma nc_spinor : NCAt spinor k := by
  unfold spinor Gr.sigma Gr.rot g w
  nc [P.D.hd, h.sigma.ne', (Real.sqrt_pos_of_pos h.sigma).ne']

lemma nc_emit : NCAt (Function.uncurry (emit s b)) (k, k.look s b) := by
  have hf : NCAt Prod.fst (k, k.look s b) := NCAt.id.fst
  have hu : NCAt (fun z => z.1.units b) (k, k.look s b) :=
    NCAt.comp (g := units b) h.nc_units hf
  have hw : NCAt (fun z => z.1.spinor) (k, k.look s b) :=
    NCAt.comp (g := spinor) h.nc_spinor hf
  unfold Function.uncurry emit m y
  nc [nc_sign (k, k.look s b) b, h.mass, h.units_pos, P.D.hd, h.spinor_ne]
  rw [P.t.ratio_rescale k.m h.sigma h.scale h.I]
  exact h.book.offered.reduced

lemma eventually : ∀ᶠ z in 𝓝 k, z.m = k.m → z.Good s b := by
  have ie : NCAt e k := by unfold e; nc
  have ik : NCAt (kin b) k := by
    unfold kin m y
    nc [h.mass, P.t.sep_pos h.mass, Y.joined_pos (P.t.sep_pos h.mass) b.site]
  have isig : NCAt (fun z => z.g.sigma) k := by unfold Gr.sigma g; nc
  have ia : NCAt (fun z => ((z.loc b, z.w), z.2)) k := by
    unfold w
    nc [h.nc_loc]
  have ir : NCAt (fun z => ⟪axis _ 0, z.ray.1⟫) k := by nc [h.nc_ray]
  filter_upwards [ie.continuousAt.tendsto.eventually_lt ik.continuousAt.tendsto h.energy,
    isig.continuousAt.eventually (lt_mem_nhds h.sigma),
    ia.continuousAt.eventually h.book.eventually,
    ir.continuousAt.eventually (lt_mem_nhds h.front)]
    with z he hs hb hr
  intro hm
  exact ⟨he, hs, hm.symm ▸ hb, hr⟩

omit h in
private lemma continuous_partial {A B C : Type} [FastBox A] [FastBox B] [FastBox C]
    {f : A × B → C} {x : A × B} (hf : AnalyticAt ℝ f x) :
    ContinuousAt (fun z => fderiv ℝ (fun t => f (z.1, t)) z.2) x := by
  refine (ContDiffAt.fderiv (m := ⊤) (x₀ := x) (f := fun z t => f (z.1, t)) ?_
    contDiffAt_snd le_top).continuousAt
  exact ContDiffAt.comp (f := fun z => (z.1.1, z.2)) (g := f) (x, x.2) hf.contDiffAt
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma continuous_dlook : ContinuousAt (dlook s b) k :=
  continuous_partial (f := look s b) h.nc_look.analyticAt

end Good
end Kit

/-! ### Ellipse display -/

/-- Read middle coordinates with the velocity gain (our velocity unit is
the departure velocity unit times `v`). -/
@[expose] def showRay {d : ℕ} (v : ℝ) (x : Ray d) : Ellipse d :=
  Middle.coords (x.1, v⁻¹ • x.2)

@[nc] lemma nc_showRay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {d : ℕ} {v : E → ℝ} {r : E → Ray d} {x : E}
    (hv : NCAt v x) (hr : NCAt r x) (hp : 0 < v x) (hf : 0 < ⟪axis _ 0, (r x).1⟫) :
    NCAt (fun z => showRay (v z) (r z)) x := by
  unfold showRay Middle.coords
  nc [hp.ne', (add_pos zero_lt_one hf).ne']

namespace Kit.Good

variable {s : Side} {b : Booth P} {k : Kit P} (h : k.Good s b)
include h

private lemma patch : Ell.Patch k.ell :=
  Ell.patch_put P.D.hd h.book.velocity h.book.transverse _

private lemma display (v : ℝ) :
    stereo ((Center.toQP _).symm (showRay v k.ray)) = (k.ray.1, v⁻¹ • k.ray.2) := by
  rw [showRay, Middle.coords, ContinuousLinearEquiv.symm_apply_apply]
  refine stereo_stereoInv P.D.hd ?_ (add_pos zero_lt_one h.front).ne'
  dsimp only [ray, IsRay]
  rw [k.orth.norm_map, real_inner_smul_right, real_inner_smul_right, k.orth.inner_map_map,
    h.patch.ray.2, mul_zero, mul_zero]
  exact ⟨h.patch.ray.1, rfl⟩

omit h in
private lemma back (z : V P.D.d) : k.g.R (k.g.Q z) = z :=
  k.orth.vadj_apply_map z

lemma unshow_showRay (v : ℝ) :
    unshow k.g (showRay v k.ray) =
      v⁻¹ • (Ell.mom k.w.J k.v k.label, ⟪axis _ 0, k.label⟫) := by
  simp only [unshow, h.display]
  dsimp only [ray]
  rw [back, map_smul, map_smul, back, smul_comm k.g.sigma, smul_inv_smul₀ h.sigma.ne',
    Ell.encode_scale, ell, Ell.encode_put P.D.hd h.book.velocity h.book.transverse]

lemma nc_unshow (v : ℝ) :
    NCAt (Function.uncurry unshow) (k.g, showRay v k.ray) := by
  have hr : NCAt (fun z => z.1.R) (k.g, showRay v k.ray) := by
    have eq (g : Gr P.D.d) : g.R = vadj (cayleyRot g.1) := rfl
    simp only [eq]
    nc [P.D.hd]
  unfold Function.uncurry unshow Gr.sigma
  apply Ell.ncAt_encode
  · nc
  · dsimp only
    rw [h.display]
    dsimp only [ray]
    rw [back]
    exact h.patch.pos.ne'

end Kit.Good

/-!
# Reference ticket

Fixed-parameter part of the proof. Data of an endpoint of a leg, including
the compact part of the panel tip (pole, yaw, normalized shape). Exact
matching `Hit` yields a simple test on this `Stamp`:

* speed and shape supply a look;
* with the individual spinor, the image of the look gives our velocity
  and an ellipse in our patch.

This test

* passes to limits at interior points including positive kinetic
  energy and velocity away from the transverse plane;
* gives a reference ticket, realizing the look at all group centers
  (after undoing the velocity similarity, even the units are the
  same as at identity);
* puts these centers in the good domain of the formula kit.
-/

@[expose] section

/-- Magnitude, yaw and pole specifying a spinor. -/
abbrev Ink (d : ℕ) := (ℝ × ℝ) × Biv d

namespace Ink

variable {d : ℕ} (x : Ink d)

def w : Spinor d :=
  (2 * Real.sqrt x.1.1) • Spinor.yaw x.1.2 (Spinor.meridian x.2)

structure Ok : Prop where
  pos : 0 < x.1.1
  norm : ‖x.2‖ = 1
  pole : ‖x.2 - Match.poleSeed d‖ ≤ 0.01

end Ink

/-- Reference data, including relative velocity, spinor data and tip shape. -/
abbrev Stamp (P : Problem) :=
  ((Mass P.D.Body × Y P.D.Ext P.D.d) × V P.D.d) × Ink P.D.d × Center P.D.d

namespace Stamp

variable (s : Side) (b : Booth P) (x : Stamp P)

abbrev m := x.1.1.1
abbrev y := x.1.1.2
abbrev v := x.1.2
abbrev ink := x.2.1
abbrev j := x.ink.1.1
abbrev shape := x.2.2

def units := P.t.units x.m b.site x.y 0
def speed := P.t.speed x.m b.site x.y 0 x.v
def circ := P.t.circ x.m b.site x.y 0 x.v
def look : Look P.D.d := ((x.speed b, x.shape), 0)

def image :=
  P.t.image x.m b.site s b.sign (x.units b) x.ink.w (x.look b)

def ticket : Ticket P.D.d := (x.v, Ell.read (x.image s b).2)

def kit (g : Gr P.D.d) : Kit P :=
  (((x.m, g.act x.y), 0, g, x.ink.w), x.ticket s b)

structure Fresh : Prop where
  ink : x.ink.Ok
  mass : x.m.Pos
  kinetic : 0 < Y.kinetic (Y.joined (P.t.sep x.m) b.site) x.y
  velocity : ⟪axis _ 0, x.v⟫ ≠ 0

structure Sharp : Prop extends Fresh b x where
  area : |Center.area _ x.shape| ≤ (x.j / x.circ b) / 10

/-- Patch conditions together with exact relative velocity. -/
structure Valid (δ : ℝ) : Prop extends Sharp b x where
  margin : 0 < δ
  aligned : (x.image s b).1 = x.v
  direction : ‖(x.image s b).2.1 - axis _ 0‖ ≤ 0.01
  momentum : x.circ b * δ ≤ ‖(x.image s b).2.2‖

end Stamp

end

private lemma inner_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ = 1) (y z : E) :
    ⟪x, z⟫ - ⟪x, y⟫ ≤ ‖y - z‖ := by
  rw [← inner_sub_right]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (by rw [hx, one_mul, norm_sub_rev]))

namespace Ink.Ok

variable {d : ℕ} {x : Ink d} (h : x.Ok) (hd : d = 2 ∨ d = 3)
include h hd

private lemma front : 0 < 1 + ⟪north d, x.2⟫ := by
  have hs : 0 ≤ ⟪north d, Match.poleSeed d⟫ := by
    rcases hd with rfl | rfl
    · exact real_inner_self_nonneg
    · change 0 ≤ ⟪north 3, east 3⟫
      rw [east_three, north_three, inner_axis_axis, ite_eq_right (by decide)]
  est [hs, h.pole, inner_lower (norm_north hd) x.2 (Match.poleSeed d)]

lemma I : x.w.I = x.1.1 := by
  rw [w, Spinor.I_smul, Spinor.I_yaw hd, Spinor.I,
    Spinor.dot_meridian hd h.norm (h.front hd), mul_pow, Real.sq_sqrt h.pos.le]
  est

lemma ne : x.w ≠ 0 := by
  have hp : 0 < x.w.I := by rw [h.I hd]; exact h.pos
  intro e
  exact hp.ne' (by rw [e, Spinor.I_zero])

lemma nc_w : NCAt w x := by
  unfold w
  nc [h.pos.ne', h.front hd]

end Ink.Ok

namespace Stamp

variable {s : Side} {b : Booth P} {x : Stamp P} {δ : ℝ}

namespace Fresh

variable (h : Fresh b x)
include h

private lemma vel_ne : x.v ≠ 0 :=
  fun e => h.velocity (by rw [e, inner_zero_right])

private lemma units_pos : (x.units b).Pos := P.t.units_pos h.mass h.kinetic
private lemma speed_pos : 0 < x.speed b := P.t.speed_pos h.mass h.kinetic h.vel_ne
private lemma circ_pos : 0 < x.circ b := P.t.circ_pos h.mass h.kinetic _

private lemma circ_eq : P.t.circOf x.m (x.units b) (x.look b).speed = x.circ b :=
  P.t.circOf_speed h.mass h.kinetic _

private lemma nc_look : NCAt (look b) x := by
  unfold look shape speed m y v
  nc [h.mass, h.kinetic, h.vel_ne]

private lemma nc_units : NCAt (units b) x := by
  unfold units m y
  nc [h.mass, h.kinetic]

private lemma nc_circ : NCAt (circ b) x := by
  unfold circ m y v
  nc [h.mass, h.kinetic]

private lemma nc_w : NCAt (fun z => z.ink.w) x :=
  NCAt.comp (g := Ink.w) (f := Stamp.ink) (h.ink.nc_w P.D.hd) NCAt.id.snd.fst

end Fresh

namespace Sharp

variable (h : Sharp b x)
include h

private lemma reduced :
    ReducedOK (x.ink.w.I / P.t.circOf x.m (x.units b) (x.look b).speed) (x.look b).shape := by
  rw [h.circ_eq, h.ink.I P.D.hd]
  intro _
  exact h.area.trans_lt ((div_lt_self (div_pos h.ink.pos h.circ_pos) (by norm_num)).trans_le
    (le_abs_self _))

private lemma nc_image (s : Side) : NCAt (image s b) x := by
  unfold image m
  nc [h.mass, Kit.Good.nc_sign x b, P.D.hd, h.units_pos, h.ink.ne P.D.hd,
    h.reduced, h.nc_units, h.nc_w, h.nc_look]

end Sharp

lemma Fresh.valid {α : Type} {l : Filter α} [l.NeBot] {z : α → Stamp P}
    (h : Fresh b x) (hz : Tendsto z l (𝓝 x))
    (hits : ∀ᶠ i in l, Valid s b (z i) δ) :
    Valid s b x δ := by
  have hc := h.nc_circ.continuousAt.tendsto.comp hz
  have hj : Tendsto (fun i => (z i).j) l (𝓝 x.j) := hz.snd_nhds.fst_nhds.fst_nhds.fst_nhds
  have ha : NCAt (fun y => Center.area _ y.shape) x := by unfold shape; nc
  have hs : Sharp b x := ⟨h, le_of_tendsto_of_tendsto
    ((ha.continuousAt.tendsto.comp hz).abs)
    ((hj.div hc h.circ_pos.ne').div_const _) (hits.mono fun _ h => h.area)⟩
  have hi := (hs.nc_image s).continuousAt.tendsto.comp hz
  refine ⟨hs, hits.exists.choose_spec.margin, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq hi.fst_nhds hz.fst_nhds.snd_nhds
      (hits.mono fun _ h => h.aligned)
  · exact le_of_tendsto (hi.snd_nhds.fst_nhds.sub_const _).norm (hits.mono fun _ h => h.direction)
  · exact le_of_tendsto_of_tendsto (hc.mul_const _) hi.snd_nhds.snd_nhds.norm
      (hits.mono fun _ h => h.momentum)

/-! ### Exactness from the isolated match -/

private lemma Fresh.image_eq (h : Fresh b x) (s : Side) (t : Match.Tip P.D.d)
    (hy : x.ink.1.2 = t.yaw) (hp : x.ink.2 = t.pole) (hc : x.shape = t.orbit.2) :
    x.image s b =
      let r := t.rays b.sign (x.j / x.circ b)
      (P.t.splitVelocity x.m b.site s (x.units b) (x.speed b) r.1.1,
        r.2.1, x.circ b • r.2.2) := by
  have hw : x.ink.w.frame = (Spinor.meridian t.pole).frame * azimuth _ t.yaw := by
    rw [Ink.w, Spinor.frame_smul P.D.hd _ _, Spinor.frame_yaw P.D.hd, hy, hp]
    exact (mul_pos zero_lt_two (Real.sqrt_pos_of_pos h.ink.pos)).ne'
  rewrite [image, Train.image_eq, hw, h.ink.I P.D.hd, Train.buildImage, h.circ_eq,
    Match.Tip.rays, reduced_azimuth P.D.hd t.yaw, ← hc]
  rewrite [show (x.look b).speed = x.speed b from rfl,
    show (x.look b).yaw = 0 from rfl, show (x.look b).shape = x.shape from rfl,
    show x.ink.1.1 = x.j from rfl]
  generalize reduced .. = y, (Spinor.meridian t.pole).frame = Q, azimuth _ t.yaw = R
  rfl

lemma Fresh.from_hit (h : Fresh b x) (hδ : 0 < δ) (t : Match.Tip P.D.d)
    (hy : x.ink.1.2 = t.yaw) (hp : x.ink.2 = t.pole) (hc : x.shape = t.orbit.2)
    (ht : Match.Hit δ t b.sign (x.j / x.circ b) (x.speed b)
      (Train.ray b.site (s.time 1) x.v)) :
    Valid s b x δ ∧ x.look b = (t.orbit, 0) ∧
      (x.image s b).2 =
        let e := (t.rays b.sign (x.j / x.circ b)).2
        (e.1, x.circ b • e.2) := by
  have he := h.image_eq s t hy hp hc
  refine ⟨⟨⟨h, hc.symm ▸ ht.area⟩, hδ, ?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only at he
    rw [ht.ray] at he
    rw [he]
    exact P.t.splitVelocity_vSpeed b.site s h.mass h.units_pos x.v
  · rw [he]
    exact ht.direction
  · rw [he]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg h.circ_pos.le]
    exact mul_le_mul_of_nonneg_left ht.momentum.1 h.circ_pos.le
  · rw [look, ← ht.speed, hc]
  · rw [he]

end Stamp

/-! ### The group box is narrow enough for display -/

section
variable {d : ℕ} {g : Gr d}

lemma mem_box : g ∈ box d ↔
    ‖g.rot‖ ≤ 0.02 ∧ |g.sigma - 1| ≤ 0.02 ∧ |g.zeta - 1| ≤ 0.02 := by
  simp [box, Prod.dist_eq, gb, Real.dist_eq, Gr.rot, Gr.sigma, Gr.zeta]

lemma subset_box (d : ℕ) : box d ⊆ Gr.box d := by
  intro g hg
  obtain ⟨h₁, h₂, h₃⟩ := mem_box.mp hg
  unfold Gr.rot at h₁
  unfold Gr.sigma at h₂
  unfold Gr.zeta at h₃
  exact ⟨mem_closedBall_zero_iff.mpr (by est [h₁]),
    ⟨by est [h₂], by est [h₂]⟩, by est [h₃], by est [h₃]⟩

lemma positive (hg : g ∈ box d) : g.Positive :=
  Gr.positive_of_mem_box (subset_box _ hg)

lemma center_box (d : ℕ) : gb d ∈ box d :=
  Metric.mem_closedBall_self (by norm_num)

lemma cayley_bound (a : Biv d) (x : V d) :
    ‖cayleyRot a x - x‖ ≤ 2 * (‖a‖ + ‖a‖ ^ 2) * ‖x‖ := by
  rw [cayleyRot, add_apply, one_apply_eq_self, add_sub_cancel_left,
    smul_apply, add_apply, mul_apply_eq_comp]
  est [norm_spin_le a x, norm_spin_le a (OAI.MathematicalPhysics.NewtonianGravity.spin a x)]

lemma Q_bound (hg : g ∈ box d) (x : V d) : ‖g.Q x - x‖ ≤ 0.05 * ‖x‖ := by
  unfold Gr.Q
  est [cayley_bound g.rot x, (mem_box.mp hg).1]

private lemma front_near (hd : d = 2 ∨ d = 3) (hg : g ∈ box d)
    {n : V d} (hn : ‖n - axis _ 0‖ ≤ 0.01) : 0 < ⟪axis _ 0, g.Q n⟫ := by
  have ha : ‖axis d 0‖ = 1 := norm_axis (by omega)
  have hi : ⟪axis d 0, axis d 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  est [inner_lower ha (g.Q n) n, Q_bound hg n, inner_lower ha n (axis _ 0), hn, ha, hi]

end

lemma units_act_scale (i : Option P.D.Ext) (m : Mass P.D.Body)
    {Q : V P.D.d →L[ℝ] V P.D.d} (hQ : IsOrth Q) (a : ℝ) {σ : ℝ} (hp : 0 < σ)
    (y : Y P.D.Ext P.D.d) (e : ℝ) :
    P.t.units m i (Y.act Q (Y.scale a σ y)) (σ^2 * e) =
      ((P.t.units m i y e).mass, σ * (P.t.units m i y e).speed) := by
  rw [P.t.units_of_kinetic _ _ _ _ (Y.kinetic_act _ hQ.norm_map _),
    P.t.units_scale _ _ _ _ hp]

/-! ### The ticket realized exactly -/

lemma Booth.abs_sign (b : Booth P) : |b.sign| = 1 := by
  unfold sign Match.parity
  cases b.2 <;> simp

namespace Stamp

variable {s : Side} {b : Booth P} {x : Stamp P} {δ : ℝ}

namespace Valid

variable (h : x.Valid s b δ)
include h

private lemma front : 0 < ⟪axis _ 0, (x.image s b).2.1⟫ := by
  simpa only [Gr.gb_Q, one_apply_eq_self] using
    front_near P.D.hd (center_box _) h.direction

private lemma offer :
    P.t.Offer x.m b.site s b.sign (x.units b) x.ink.w (x.look b) where
  dim := P.D.hd
  mass := h.mass
  flip := b.abs_sign
  units := h.units_pos
  spin := h.ink.ne P.D.hd
  speed := h.speed_pos
  angle := by
    change |(0 : ℝ)| < _
    rw [abs_zero]
    exact Real.pi_div_two_pos
  reduced := h.reduced
  velocity := by
    rw [← image, h.aligned]
    exact h.velocity
  pos := h.front
  momentum := norm_pos_iff.mp ((mul_pos h.circ_pos h.margin).trans_le h.momentum)

private lemma ticket_eq : x.ticket s b =
    P.t.offer x.m b.site s b.sign (x.units b) x.ink.w (x.look b) := by
  rw [ticket, ← h.aligned]
  rfl

lemma nc_ticket : NCAt (ticket s b) x := by
  unfold ticket v
  nc [h.nc_image s, h.front.ne']

lemma kit_ell (g) : (x.kit s b g).ell = (x.image s b).2 := by
  change Ell.put x.ink.w.J (x.ticket s b).1 (x.ticket s b).2 = _
  rw [h.ticket_eq, image, h.offer.image_of_ticket]

variable {g : Gr P.D.d} (hg : g ∈ box P.D.d)
include hg

omit h in
private lemma kit_loc : (x.kit s b g).loc b = x.units b := by
  have hu := units_act_scale (P := P) b.site x.m (g.isRot_Q P.D.hd).isOrth g.lengthFactor
    (positive hg).sigma x.y 0
  rw [mul_zero, ← Gr.act_apply] at hu
  change (x.kit s b g).units b = ((x.units b).mass, g.sigma * (x.units b).speed) at hu
  rw [Kit.loc, hu]
  exact Prod.ext rfl (mul_div_cancel_left₀ _ (positive hg).sigma.ne')

lemma kit_look : (x.kit s b g).look s b = x.look b := by
  rw [Kit.look, kit_loc hg]
  change P.t.request x.m b.site s b.sign (x.units b) x.ink.w (x.ticket s b) = _
  rw [h.ticket_eq, h.offer.inverse]

lemma kit_good : (x.kit s b g).Good s b where
  energy := by
    change 0 < Y.kinetic (Y.joined (P.t.sep x.m) b.site) (g.act x.y)
    rw [Gr.act_apply, Y.kinetic_act _ (g.isRot_Q P.D.hd).isOrth.norm_map, Y.kinetic_scale]
    exact mul_pos (pow_pos (positive hg).sigma _) h.kinetic
  sigma := (positive hg).sigma
  book := by
    rw [kit_loc hg]
    exact ⟨x.look b, h.offer, h.ticket_eq.symm⟩
  front := by
    rw [Kit.ray, h.kit_ell]
    exact front_near P.D.hd hg h.direction

lemma kit_limit {α : Type} {l : Filter α} {z : α → Stamp P} {f : α → Gr P.D.d}
    (hz : Tendsto z l (𝓝 x)) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => (z i).kit s b (f i)) l (𝓝 (x.kit s b g)) := by
  have hc : NCAt (fun p : Gr P.D.d × Stamp P => p.1.act p.2.y) (g, x) := by
    simp only [Gr.act_apply]
    unfold Gr.lengthFactor Gr.Q Gr.rot Gr.zeta Gr.sigma y
    nc [P.D.hd, pow_ne_zero 2 (positive hg).sigma.ne']
  have hy := hc.continuousAt.tendsto.comp (hf.prodMk_nhds hz)
  have hw := h.nc_w.continuousAt.tendsto.comp hz
  have ht := h.nc_ticket.continuousAt.tendsto.comp hz
  have hm := hz.fst_nhds.fst_nhds.fst_nhds
  exact ((hm.prodMk_nhds hy).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (hf.prodMk_nhds hw))).prodMk_nhds ht

end Valid
end Stamp

/-! ### Dimension checks for half flights -/

open Module
open Three (Dim)

lemma virtual_dim (D : Dim) : finrank ℝ (Spread D (Ticket D.d)) = finrank ℝ (Spread D D.Z) := by
  rw [finrank_prod, finrank_prod (M' := D.Z)]
  congr 1
  simp [Ticket, V, Dim.Z, Three.Pairs, Three.Axis, finrank_prod]

lemma middle_dim (D : Dim) (hp : 2 ≤ D.p) :
    finrank ℝ (Spread D (Ticket D.d)) = finrank ℝ (Middle D.Ext D.d) := by
  have bal := Gauge.shape_balance hp D.hd
  simp only [Spread, Ticket, Seat, Gr, Biv, V, Spinor, Middle, Y, SiteRow,
    Dim.Ext, finrank_prod, finrank_pi_fintype, mul_assoc, mul_add,
    finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin] at bal ⊢
  omega

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Half
