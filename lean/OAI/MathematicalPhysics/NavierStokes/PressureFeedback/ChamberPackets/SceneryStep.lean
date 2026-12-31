module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Oculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Toll
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Berth
import OAI.Analysis.AsymptoticField.Growth
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# Realizing nominal scenery

Once raw footage (from VR's release step) has been extended to the wall by
the `Cage` machinery, choose weights and a depth giving static
movement control (`buildScenery`). The heart of this step is the
choice of depth `Take.resolved`.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Filter Analysis.AsymptoticField

namespace Backstage

open scoped FastCol Matrix Matrix.Norms.Elementwise FastVector
open Inventory ReelClock

/-! ## Reading realized footage

For a realization of the inventory (`RawSet`), the remaining solver-side
choices are weight and depth; a `Take` packages just these, and lets us
transport claims about a realized camera and staff by definitional equality.
We collect here basic facts about those projections, including transfer
of the zone conditions and of flat positions and derivatives. -/

section

open Cage

structure Take where
  fees : RepresentativeSequence (Fin 6 → Weight)
  depth : RepresentativeSequence (ℝ → ℝ)

variable [p : Params] [Scale] [ReelClock] [Inventory] [RawSet] [Weft]

namespace Take

def cam (r : Take) (i) := Weft.camera i (r.fees i)
def staff (r : Take) (i) := Weft.staff i (r.depth i)

abbrev scene (r : Take) : Scenery := ⟨r.cam, r.staff⟩

end Take

omit [Inventory] in
lemma take_exists [g : Scenery] [Scenery.Stitched] : ∃ r : Take, g = r.scene := by
  refine ⟨⟨(fun i => (Scenery.c i).w), (fun i => (Scenery.f i).R)⟩, ?_⟩
  exact congrArg₂ Scenery.mk (funext Scenery.Stitched.camera) (funext Scenery.Stitched.staff)

open RawSet

variable [Inventory.Released] (r : Take)

lemma Take.flat : Ev i, (r.cam i).FlatOk := by
  filter_upwards [Released.plays.ok] with i hi
  exact hi.window.flat ..

namespace Take

lemma collarC : Collar (fun i => (r.cam i).C) s.C :=
  collar (Released.plays.ok.mono fun _ h => h.window.C) Released.plays.window.C

lemma collarA : Collar (fun i => (r.cam i).A) s.A :=
  Backstage.collarA

lemma collarB : Collar (fun i => (r.cam i).B) s.B :=
  Backstage.collarB

lemma collarW : Collar (fun i => (r.cam i).W) (fun x => s.W (x 2)) :=
  collar (Released.plays.ok.mono fun _ h => h.window.W) Released.plays.window.W

variable {X : RepresentativeSequence R3} {x : AsymptoticVector3}

/-- Raw core labels are always moderate. -/
lemma capture {l} (h : Ev i, X i ∈ (r.cam i).C l)
    (hl : l ∈ levels := by constructor <;> norm_num) :
    ∃ x, VRep X x := by
  apply captureMark
  filter_upwards [Released.plays.ok, h] with i hi hx
  exact (hi.window.C.high hl hx).trans (by norm_num)

lemma active_core {l} (h : Ev i, X i ∈ (r.cam i).A l ∪ (r.cam i).B l)
    (hl : l ≤ 1000 := by norm_num) :
    Ev i, X i ∈ (r.cam i).C 0 := by
  filter_upwards [r.flat, h] with i c g
  exact c.cabins_inside hl le_rfl g

lemma axis (hx : VRep X x) (hw : s.W (x 2) ≤ 0.4)
    {D : RepresentativeSequence R3} {d : AsymptoticVector3} (hd : VRep D d) :
    Represents (fun i => (r.cam i).axis ((r.cam i).lane (X i 2)) (D i))
      (s.axis (s.lane (x 2)) ⬝ᵥ hor d) := by
  let lift := Released.plays.window
  refine (lift.axis _ hd).congr ?_
  filter_upwards [lift.lane (hx.comp 2) (hw.trans (by norm_num))] with i hi
  rw [← hi]
  rfl

lemma phase (hx : VRep X x) (hw : s.W (x 2) ≤ 0.4)
    {D : RepresentativeSequence R3} {d : AsymptoticVector3} (hd : VRep D d) :
    Represents (fun i => (r.cam i).phase ((r.cam i).lane (X i 2)) (D i)) (s.phase x d) :=
  fun j => (Released.plays.window.K j).mul (r.axis hx hw hd)

/-! ## Pose correspondence -/

variable {T : RepresentativeSequence ℝ} {t : 𝓡} {B : RepresentativeSequence Ang} {β : VR.Ang}
variable [Inventory.OK] [ReelClock.OK]

omit [Weft] [RawSet] [ReelClock.OK] [Inventory.Released] in
private lemma at_point {shot z η} (h : Reading shot z η T t B β)
    (hx : VRep X x) (hl : s.C x ≤ 0.4) :
    VRep (fun i => (shot i).Y (T i, X i, B i)) (z.Y (t, x, β)) ∧
    MRep (fun i => fderiv ℝ (fun w => (shot i).Y (T i, w, B i)) (X i)) (z.F (t, x, β)) ∧
    VRep (fun i => (shot i).η (X i, B i)) (η (x, β)) :=
  have o : x ∈ outer := hl.trans_lt (by norm_num)
  ⟨h.y.rep o hx, h.y.fderiv (open_aperture _) o hx, h.eta.rep trivial hx⟩

lemma poseFull (ht : At T t) (hb : Wrap B β) (hx : VRep X x) (hl : s.C x ≤ 0.4) :
    VRep (fun i => (r.staff i).y (T i) (X i, B i)) (y.Y (t, x, β)) ∧
    MRep (fun i => (r.staff i).F (T i) (X i, B i)) (y.F (t, x, β)) ∧
    VRep (fun i => (r.staff i).η (X i, B i)) (l.η (x, β)) :=
  at_point (readings ht ht.mem hb).1 hx hl

lemma poseMuted (ht : At T t) (hb : Wrap B β) (hx : VRep X x) (hl : s.C x ≤ 0.4) :
    VRep (fun i => (r.staff i).o.y (T i) (X i, B i)) (y.mute.Y (t, x, β)) ∧
    MRep (fun i => (r.staff i).o.F (T i) (X i, B i)) (y.mute.F (t, x, β)) ∧
    VRep (fun i => (r.staff i).o.η (X i, B i)) (l.muted (x, β)) :=
  at_point (readings ht ht.mem hb).2.1 hx hl

lemma poseU (ht : At T t) (hb : Wrap B β) (hx : VRep X x) (hl : s.C x ≤ 0.4) :
    VRep (fun i => (r.staff i).u (T i) (X i, B i)) (y.u (t, x, β)) ∧
    MRep (fun i => jac ((r.staff i).u (T i)) (X i, B i)) (VR.labJac y.u (t, x, β)) :=
  have u := (readings ht ht.mem hb).2.2
  have o : x ∈ outer := hl.trans_lt (by norm_num)
  ⟨u.rep o hx, u.fderiv (open_aperture _) o hx⟩

end Take

end

/-! ## The raw static test is captured by the Col test

Shadows of test points use **adjusted angles** differing by whole
periods. Thus arbitrary raw points (in the flat core) have shadows.
The second point of the test step can then use angles adjusted
*compatibly with the first* (where needed): indeed we can capture
increments of angle **plus phase** as well as the phase increments
themselves. -/

open Cage Quote
open VR (Footage bill)

section

variable [Scale]

private lemma Wrap.move {A A' P : RepresentativeSequence Ang} {α δ π : VR.Ang} (h : Wrap A α)
    (hp : Represents P π) (hd : Represents (fun i => A' i - A i + P i) δ) :
    Wrap A' (δ - π + α) := by
  obtain ⟨B, hb, hw⟩ := h
  refine ⟨_, (fun j => ((hd j).sub (hp j)).add (hb j)), ?_⟩
  intro i j
  obtain ⟨n, hn⟩ := hw i j
  refine ⟨n, ?_⟩
  dsimp only
  rw [Pi.add_apply, Pi.sub_apply, add_sub_cancel_right, add_assoc, ← hn, sub_add_cancel]

lemma Quote.lt_one {D : RepresentativeSequence ℝ} {d} (h : Quote D d) (hd : d < 1) (i) : D i < 1 := by
  obtain ⟨_, rfl, rfl⟩ := h
  simpa only [scalePower_zero, Pi.one_apply] using scalePower_lt (Real.exp_lt_one_iff.mp hd) i

variable [p : Params] [ReelClock] [RawSet] [Weft]

/-- Shadow of a raw spacetime test point. -/
structure Shadow (r : Take) (T : RepresentativeSequence ℝ)
    (X : RepresentativeSequence World) (x : VR.Pt) : Prop where
  time : At T x.1
  core : Ev i, (X i).1 ∈ (r.cam i).C 1000
  pt : VRep (fun i => (X i).1) x.2.1
  angle : Wrap (fun i => (X i).2) x.2.2

/-- Start the test here. -/
def Start (r : Take) (X : RepresentativeSequence World) : Prop :=
  Ev i, (X i).1 ∈ (r.cam i).C 950

variable {r : Take} {T : RepresentativeSequence ℝ} {X X' : RepresentativeSequence World} {x : VR.Pt}

lemma Shadow.turn (h : Shadow r T X x) (A : RepresentativeSequence Ang) :
    ∃ α, Shadow r T (fun i => ((X i).1, A i)) (x.1, x.2.1, α) := by
  obtain ⟨α, ha⟩ := wrap A
  exact ⟨α, h.time, h.core, h.pt, ha⟩

variable [Inventory] [Released]

lemma Start.shadow (h : Start r X) {t} (ht : At T t) :
    ∃ x, Shadow r T X x ∧ x.1 = t := by
  have core : Ev i, (X i).1 ∈ (r.cam i).C 1000 := by
    filter_upwards [h, r.flat] with i hx hi
    exact hi.C.mono (show (950 : ℝ) ≤ 1000 by norm_num) hx
  obtain ⟨v, hv⟩ := r.capture core
  obtain ⟨α, ha⟩ := wrap (fun i => (X i).2)
  exact ⟨(t, v, α), ⟨ht, core, hv, ha⟩, rfl⟩

lemma Shadow.lit (h : Shadow r T X x) : s.C x.2.1 ≤ 0.4 :=
  r.collarC.trap h.pt h.core

lemma Take.slate (r : Take) : Ev i, (r.staff i).Slate (r.cam i) :=
  Released.plays.ok.mono fun _ h => h.slate ..

lemma Take.cheap (r : Take) :
    Ev i, ∀ l ∈ levels, ∀ x, ‖fderiv ℝ ((r.cam i).C.cut l) x‖ ≤ (bills i).a 700.1 :=
  Released.plays.ok.mono fun _ h _ hl => h.window.cheap hl

/-! ## Capturing the step -/

section

variable [Separated p]

private lemma Start.reach (h : Start r X)
    (step : Ev i, (r.cam i).Step (X i) (X' i)) :
    Ev i, (X' i).1 ∈ (r.cam i).C 1000 := by
  filter_upwards [h, step, r.flat, r.cheap] with i hx hi ok cheap
  have lev : 950 ∈ levels := by constructor <;> norm_num
  have smooth : Differentiable ℝ ((r.cam i).C.cut 950) :=
    (smooth_slice (ok.C.ultra lev 0).smooth 0).differentiable (by simp)
  have g := (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun x _ => smooth x)
    (fun x _ => cheap _ lev x) (mem_univ (X i).1) (mem_univ (X' i).1)
  have dist := g.trans (mul_le_mul_of_nonneg_left hi.horizontal ((cost _).pos i).le)
  have d := ((cost 700.1).mul ((cost 700.001).mul rx)).lt_one (by trop []) i
  have k : (r.cam i).C.cut 950 (X' i).1 ≠ 0 := by
    intro z
    apply not_lt_of_ge dist
    rw [z, (ok.C.one lev hx).self_of_nhds, zero_sub, norm_neg, norm_one]
    exact d
  have w : (bills i).tick ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_scalePower (by separate) i))
  exact ok.C.mono (show 950 + _ ≤ _ from ((add_le_add_right w 950).trans (by norm_num)))
    (ok.C.supp lev k)

lemma Shadow.step (h : Shadow r T X x) (hx : Start r X)
    (hs : Ev i, (r.cam i).Step (X i) (X' i)) :
    ∃ x', Shadow r T X' x' ∧ Footage.Change s x.2.1 (x' - x) := by
  have reach := hx.reach hs
  obtain ⟨v, hv⟩ := r.capture reach
  have dx := hv.sub h.pt
  have vt : (v - x.2.1) 2 = 0 := by
    rw [Pi.sub_apply, sub_eq_zero]
    exact (hv.comp 2).eq ((h.pt.comp 2).congr (hs.mono fun _ h => h.vertical.symm))
  have hz : ‖hor (v - x.2.1)‖ ≤ (VR.κ 0.982)⁻¹ := by
    have k := ((cost 700.001).mul rx).bound dx (hs.mono fun _ h => h.horizontal)
    refine (norm_hor_le _).trans (k.trans ?_)
    trop []

  by_cases hw : s.W (x.2.1 2) ≤ 0.4
  swap
  · obtain ⟨α, ha⟩ := wrap (fun i => (X' i).2)
    exact ⟨(x.1, v, α), ⟨h.time, reach, hv, ha⟩,
      sub_self _, hz, vt, fun k => False.elim (hw k)⟩

  let φ := s.phase x.2.1 (v - x.2.1)
  let P i := (r.cam i).phase ((r.cam i).lane ((X i).1 2)) ((X' i).1 - (X i).1)
  have hp : Represents P φ := r.phase h.pt hw dx
  have read (j) := ((cost 700.001).mul (ra j)).capture
    (X := fun i => ((X' i).2 - (X i).2 + P i) j)
    (hs.mono fun _ h => h.angle j)
  choose δ hd bound using read
  refine ⟨(x.1, v, δ - φ + x.2.2), ⟨h.time, reach, hv, h.angle.move hp hd⟩,
    sub_self _, hz, vt, ?_⟩
  intro _ j hj
  change ‖(δ - φ + x.2.2 - x.2.2) j + φ j‖ ≤ _
  rw [add_sub_cancel_right, Pi.sub_apply, sub_add_cancel]
  refine (bound j).trans ?_
  rw [VR.sticker, ite_eq_right hj, Footage.changeRate]
  split <;> trop []

end

/-! ## Reading poses -/

variable [Inventory.OK] [ReelClock.OK]

namespace Shadow

lemma ticket (h : Shadow r T X x) : StaticTicket x := by
  have ready := OK.ready
  have ht := OK.inside h.time.mem
  exact static_ticket ⟨ht, ready.patch.on (h.lit.trans (by norm_num)), trivial⟩

/-- Pose correspondence at a point in muted view. -/
structure Read (r : Take) (T : RepresentativeSequence ℝ)
    (X : RepresentativeSequence World) (x : VR.Pt) : Prop where
  pos : VRep (fun i => (r.staff i).o.y (T i) (X i)) (y.mute.Y x)
  F : MRep (fun i => (r.staff i).o.F (T i) (X i)) (y.mute.F x)
  u : VRep (fun i => (r.staff i).u (T i) (X i)) (y.u x)
  jac : MRep (fun i => jac ((r.staff i).u (T i)) (X i)) (VR.labJac y.u x)

lemma read (h : Shadow r T X x) : Read r T X x := by
  obtain ⟨a, b, -⟩ := r.poseMuted h.time h.angle h.pt h.lit
  obtain ⟨d, e⟩ := r.poseU h.time h.angle h.pt h.lit
  exact ⟨a, b, d, e⟩

lemma H (h : Shadow r T X x) :
    MRep (fun i => 1 + jac ((r.staff i).u (T i)) (X i)) (y.H x) :=
  MRep.one.add h.read.jac

variable [Separated p]

lemma G (h : Shadow r T X x) :
    MRep (fun i => (r.staff i).focusJac (T i) (X i)) (y.mute.G x) :=
  h.read.F.comp (h.H.inverse h.ticket.detH)

lemma inv (h : Shadow r T X x) :
    MRep (fun i => ((r.staff i).o.F (T i) (X i)).inverse) ((y.mute.F x)⁻¹) :=
  h.read.F.inverse h.ticket.detF

omit [Separated p] [ReelClock.OK] in
lemma quiet (h : Shadow r T X x) (hw : ¬ s.W (x.2.1 2) ≤ 0.4) :
    Ev i, (r.staff i).u (T i) (X i) = 0 := by
  have off : Ev i, (X i).1 ∉ (r.cam i).A 1000 := by
    apply holds_not.mpr
    intro bad
    have hh := r.collarA.trap h.pt bad
    exact hw ((OK.ready.patch.screen.a (hh.trans (by norm_num))).2.trans (by norm_num))
  filter_upwards [r.slate, r.flat, off] with i s f n
  exact s.u_live _ _ (fun w => n (f.A.mono (by norm_num) w)) _

end Shadow

end

/-! ## Static movement through the full raw interval

* For any raw time sequence, we have a suitable depth sequence,
  quoted from inventory via clipping the time.
* The shadow of an arbitrary raw start point is a point in the
  core of the workspace. Thus the (twisted) ticket applies there
  and gives all one-point tests with this depth.
* Likewise the raw movement step casts a shadow which is a
  permitted change. Read out the two-point tests too.
* Choice produces simultaneous (not necessarily regular) depth for every
  time and test. -/

private lemma two_columns {M : Mat 3 3} {B : ℝ}
    (h : ∀ j : Fin 2, 2 * ‖M (unitVec j.castSucc)‖ ≤ B) (v : R3) (hv : v 2 = 0) :
    ‖M v‖ ≤ B * ‖v‖ := by
  conv_lhs => rw [← sum_unitVec v, Fin.sum_univ_castSucc]
  change ‖M (_ + v 2 • _)‖ ≤ _
  rw [hv, zero_smul, add_zero, map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 2, ‖v‖ * (B / 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le _ _)
        ((le_div_iff₀' two_pos).mpr (h j)) (norm_nonneg _) (norm_nonneg _)
    _ = B * ‖v‖ := by rw [Fin.sum_univ_two]; ring

section

variable {p : CostBounds}

/-- Two-point conclusions of the test. -/
private structure Response (f : Staff) (c : Camera p) (t : ℝ) (x x' : World) : Prop where
  position : ‖f.o.y t x' - f.o.y t x‖ ≤ (p.a 703)⁻¹
  taper : ∀ l ∈ Icc (80 : ℝ) 920, ‖f.o.y t x' - f.o.y t x‖ *
    ‖(fderiv ℝ (c.C.cut l) x.1).comp (f.o.F t x).inverse‖ ≤ (p.a 701)⁻¹
  relative : ‖(f.focusJac t x' - f.focusJac t x) * (f.focusJac t x).inverse‖ ≤ (p.a 701)⁻¹
  phase (i) : |c.phase (c.lane (x.1 2)) (f.u t x' - f.u t x) i| ≤ (p.a 701)⁻¹ * p.ra i

end

variable [p : Params] [Separated p]

private lemma gap : bill 814 < bill 818 := by trop []

private lemma cushion : (bill 702)⁻¹ < (bill 701)⁻¹ := by trop []

variable [Scale] [Inventory] [ReelClock] [RawSet] [Weft]
variable [Released] [Inventory.OK] [ReelClock.OK]

namespace Shadow

variable {r : Take} {T D : RepresentativeSequence ℝ}
  {X X' : RepresentativeSequence World} {x x' : VR.Pt}
variable (h : Shadow r T X x) (h' : Shadow r T X' x')
  (step : Footage.Change s x.2.1 (x' - x))

include h

private lemma horizontal (q : Quote D (R x.1)) :
    Ev i, ∀ v : R3, v 2 = 0 →
      ‖(r.staff i).o.F (T i) (X i) v‖ ≤ (bills i).a 818 / D i * ‖v‖ := by
  have col : Ev i, ∀ j : Fin 2, 2 * ‖(r.staff i).o.F (T i) (X i) (unitVec j.castSucc)‖ ≤
      (bills i).a 818 / D i := by
    refine holds_all_fin.mpr fun j => ?_
    have m := h.read.F.apply (vrep_unitVec j.castSucc)
    have b := (h.ticket.horizontal j).trans_lt (div_lt_div_of_pos_right gap h.ticket.positive)
    -- Doubling a column still fits.
    have k := ((cost 818).div q).vector (m.add m)
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt b b))
    simpa only [← two_smul ℝ, norm_smul, Real.norm_of_nonneg two_pos.le] using k
  exact col.mono fun _ w => two_columns w

private lemma angular (q : Quote D (R x.1)) :
    Ev i, ∀ B, ‖(r.staff i).o.y (T i) ((X i).1, B) - (r.staff i).o.y (T i) (X i)‖ ≤
      ((bills i).a 820 * D i)⁻¹ := by
  refine holds_all.mpr fun B => ?_
  obtain ⟨β, k⟩ := h.turn B
  refine ((cost 820).mul q).inv.vector (k.read.pos.sub h.read.pos) ?_
  exact (h.ticket.angle k.ticket).trans_lt (by trop [h.ticket.positive])

section

include h' step

private lemma phase :
    Ev i, ∀ j, |(r.cam i).phase ((r.cam i).lane ((X i).1 2))
        ((r.staff i).u (T i) (X' i) - (r.staff i).u (T i) (X i)) j| ≤
      ((bills i).a 701)⁻¹ * (bills i).ra j := by
  refine holds_all_fin.mpr fun j => ?_
  have q := (cost 701).inv.mul (ra j)
  by_cases hw : s.W (x.2.1 2) ≤ 0.4
  · refine q.scalar ((r.phase h.pt hw (h'.read.u.sub h.read.u)) j) ?_
    have k := h.ticket.move.pay step hw j
    rw [add_sub_cancel, mul_inv] at k
    exact k.trans_lt (mul_lt_mul_of_pos_right cushion (inv_pos.mpr (VR.sticker_pos _)))
  have hw' : ¬ s.W (x'.2.1 2) ≤ 0.4 := by rwa [show x'.2.1 2 = _ from sub_eq_zero.mp step.vert]
  filter_upwards [h.quiet hw, h'.quiet hw'] with i a b
  simp only [a, b, sub_self, Camera.phase, map_zero, mul_zero, abs_zero]
  exact (q.pos i).le

private lemma taper :
    Ev i, ∀ l ∈ Icc (80 : ℝ) 920,
      ‖(r.staff i).o.y (T i) (X' i) - (r.staff i).o.y (T i) (X i)‖ *
      ‖(fderiv ℝ ((r.cam i).C.cut l) (X i).1).comp
        ((r.staff i).o.F (T i) (X i)).inverse‖ ≤ ((bills i).a 701)⁻¹ := by
  have lev : Icc (80 : ℝ) 920 ⊆ levels := Icc_subset_Icc (by norm_num) (by norm_num)

  rcases le_total (s.C x.2.1) (-0.4) with a | a
  · -- Cutoff locally constant.
    filter_upwards [r.collarC.inside h.pt a 0, r.flat] with i hx ok
    intro l hl
    have g := ok.C.one (lev hl) (ok.C.mono (lev hl).1 hx)
    rw [g.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
    exact ((cost _).inv.pos i).le

  -- Outer movement saves the cutoff derivative and the inverse.
  have k := ((cost 701).inv.div (cost 700.1)).pair (h'.read.pos.sub h.read.pos) h.inv
    ((h.ticket.outer h'.ticket step (le_trans (by norm_num) a)).trans_lt (by trop []))
  filter_upwards [k, r.cheap] with i ki cheap
  intro l hl
  refine le_trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (cheap l (lev hl) _) (norm_nonneg _))) (norm_nonneg _)) ?_
  rw [mul_left_comm]
  exact (le_div_iff₀' ((cost _).pos i)).mp ki

end

private lemma responses (hx : Start r X) :
    Ev i, ∀ z, (r.cam i).Step (X i) z →
      Response (r.staff i) (r.cam i) (T i) (X i) z := by
  refine holds_all.mpr fun X' => holds_imp.mpr fun hs => ?_
  obtain ⟨x', h', g⟩ := h.step hx hs
  have position := (cost 703).inv.vector (h'.read.pos.sub h.read.pos)
    ((h.ticket.small h'.ticket g).trans_lt (by trop []))
  have relative := (cost 701).inv.matrix ((h'.G.sub h.G).comp (h.G.inverse h.ticket.detG))
    ((h.ticket.relative h'.ticket g).trans_lt cushion)
  filter_upwards [position, h.taper h' g, relative, h.phase h' g] with i a b c d
  exact ⟨a, b, c, d⟩

/-- Reading all tests at the shadow. Only the scalar resolution matters;
the depth assignment at other times is immaterial. -/
private lemma scan (hx : Start r X) (q : Quote D (R x.1)) :
    Ev i, ∀ d : ℝ → ℝ, d (T i) = D i →
      (Weft.staff i d).Static (r.cam i) (T i) (X i) := by
  have k := h.ticket
  have m := k.move
  have inverse := ((cost 818).mul q).matrix h.inv
    (k.inverse.trans_lt (mul_lt_mul_of_pos_right gap k.positive))
  have gauge := (cost 820).inv.vector h.read.u
    (m.u.trans_lt (by trop []))
  have jac := (cost 818).matrix h.read.jac (k.gauge.trans_lt gap)
  have det := (cost 701).inv.scalar (h.H.det.sub Represents.one) (m.determinant.trans_lt cushion)
  filter_upwards [inverse, h.horizontal q, h.angular q, gauge, jac, det, h.responses hx]
    with i inv hor ang u j e resp
  intro d hd
  rw [← hd] at inv hor ang
  exact ⟨inv, hor, ang, u, j, e,
    fun g => (resp _ g).position, fun g => (resp _ g).taper,
    fun g => (resp _ g).relative, fun g => (resp _ g).phase⟩

end Shadow

/-- Choose resolution for the raw geometry test. -/
lemma Take.resolved (r : Take) : Ev i, ∃ d : ℝ → ℝ,
    ∀ t, 0 < d t ∧ ∀ x, x.1 ∈ (r.cam i).C 950 →
      (Weft.staff i d).Static (r.cam i) t x := by
  have h : Ev i, ∀ t, ∃ depth : ℝ, 0 < depth ∧
      ∀ x, x.1 ∈ (r.cam i).C 950 → ∀ d : ℝ → ℝ, d t = depth →
        (Weft.staff i d).Static (r.cam i) t x := by
    refine holds_all.mpr fun T => holds_exists.mpr ?_
    obtain ⟨t, ht⟩ := time_shadow T
    have b := OK.ready.look.depth t (OK.inside ht.mem)
    obtain ⟨D, q⟩ := Quote.exists_of_pos (one_pos.trans_le b.1)
    refine ⟨D, holds_and.mpr ⟨.of_forall q.pos, ?_⟩⟩
    refine holds_all.mpr fun X => holds_imp.mpr fun (hx : Start r X) => ?_
    obtain ⟨x, g, rfl⟩ := hx.shadow ht
    exact g.scan hx q

  filter_upwards [h] with i hi
  choose d pos k using hi
  exact ⟨d, fun t => ⟨pos t, fun x hx => k t x hx d rfl⟩⟩

end Backstage

/-! ## Building scenery -/

open Cage Scenery Backstage

theorem buildScenery :
    WStep (Inventory.OK Inventory.Released ReelClock.OK Threads Telephoto.OK)
      (Scenery Stitched Timed Focusing : Seated) := by
  filter_upwards [eventually_isSeparated, Toll.issue] with p sep issue
  intros
  let blank : Take := ⟨0, 0⟩

  -- The Col focus property covers raw active sets. Thus issue weights.
  have focus : Toll.Focus Telephoto.focus (fun i => (blank.cam i).A 1000) := by
    refine ⟨Telephoto.OK.reg, Telephoto.OK.bound, fun X hx => ?_⟩
    have core := blank.active_core (hx.mono fun _ g => Or.inl g)
    obtain ⟨x, h⟩ := blank.capture core
    exact ⟨_, h.comp 2, Telephoto.OK.localize (blank.collarA.trap h hx)⟩
  obtain ⟨w, toll, reads⟩ := issue focus ReelClock.a ReelClock.b

  -- Choose depth.
  obtain ⟨d, static⟩ := holds_exists.mp (Take.resolved ⟨w, 0⟩)
  let r : Take := ⟨w, d⟩
  let g := r.scene
  refine ⟨g, ⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨fun _ => rfl, fun _ => rfl⟩, ⟨reads⟩, ⟨?_⟩⟩
  filter_upwards [r.flat, r.slate, Threads.ok, toll, static] with i flat slate threads fee test
  have woven := threads (w i) (d i)
  have weight := fee (r.cam i) (fun _ h => h) rfl
  exact ⟨⟨flat, woven.chart, weight.toWeightOK⟩, weight, slate, woven,
    fun t => (test t).1, fun t => (test t).2 _⟩

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
