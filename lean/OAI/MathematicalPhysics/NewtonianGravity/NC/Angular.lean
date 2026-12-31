module

public import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open scoped RealInnerProductSpace FastNormed FastAng
open ContinuousLinearMap

variable {d : ℕ}
variable {α : Type*} {m : Mode} {C : Ctx α}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {x : E}

section

/-! ## Rotations and spinors

For spinor frames, guard the spinor; for the angular momentum map `J`
we don't need a guard.
-/

@[nc] theorem RunsR.turn {u : α → Biv d} {t : α → ℝ}
    (hu : RunsR m C u) (ht : RunsR m C t) :
    RunsR m C (fun a => turn (u a) (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn
  nc

@[nc] theorem NCAt.turn {u : E → Biv d} {t : E → ℝ}
    (hu : NCAt u x) (ht : NCAt t x) :
    NCAt (fun a => turn (u a) (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn
  nc

@[nc] theorem RunsR.azimuth {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => azimuth d (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.azimuth
  nc

@[nc] theorem NCAt.azimuth {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => azimuth d (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.azimuth
  nc

@[nc] theorem RunsR.turn2 {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => turn2 (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn2
  nc

@[nc] theorem NCAt.turn2 {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => turn2 (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn2
  nc

@[nc] theorem RunsR.turn3 {u : α → V 3} {t : α → ℝ}
    (hu : RunsR m C u) (ht : RunsR m C t) :
    RunsR m C (fun a => turn3 (u a) (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn3
  nc

@[nc] theorem NCAt.turn3 {u : E → V 3} {t : E → ℝ}
    (hu : NCAt u x) (ht : NCAt t x) :
    NCAt (fun a => turn3 (u a) (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.turn3
  nc

@[nc] theorem RunsR.unitDir {u : α → V d}
    (hu : RunsR m C u)
    (h : Guarded C (fun a => ‖(u a)‖)) :
    RunsR m C (fun a => unitDir (u a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.unitDir
  nc [h.norm]

@[nc] theorem NCAt.unitDir {u : E → V d}
    (hu : NCAt u x)
    (h : (u x) ≠ 0) :
    NCAt (fun a => unitDir (u a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.unitDir
  nc [norm_ne_zero_iff.mpr h]

@[nc] theorem RunsR.vadj {n} : RunsR m C (fun _ => @vadj d n) :=
  .clm fun _ h => h.adjoint

/-! Spinor algebra. We only need a little quaternion arithmetic for the
linear and bilinear constants. -/
open scoped Quaternion
open Quaternion (linearIsometryEquivTuple)
open Spinor

@[local nc] private lemma mkQ {p q r s : α → ℝ} (hp : RunsR m C p) (hq : RunsR m C q)
    (hr : RunsR m C r) (hs : RunsR m C s) :
    RunsR (E := ℍ) m C (fun a => (⟨p a, q a, r a, s a⟩ : ℍ)) := by
  refine (runsR_ofEquiv linearIsometryEquivTuple.toContinuousLinearEquiv).mpr
    (.vector (fun i => ?_))
  match i with
  | 0 => exact hp
  | 1 => exact hq
  | 2 => exact hr
  | 3 => exact hs

variable {u : α → ℍ}

private lemma component (hu : RunsR m C u) (i : Fin 4) :
    RunsR m C (fun a => linearIsometryEquivTuple (u a) i) :=
  ((runsR_ofEquiv linearIsometryEquivTuple.toContinuousLinearEquiv).mp hu).ofLp_pi.apply i

@[local nc] private lemma reQ (hu : RunsR m C u) :
    RunsR m C (fun a => (u a).re) := component hu 0
@[local nc] private lemma imIQ (hu : RunsR m C u) :
    RunsR m C (fun a => (u a).imI) := component hu 1
@[local nc] private lemma imJQ (hu : RunsR m C u) :
    RunsR m C (fun a => (u a).imJ) := component hu 2
@[local nc] private lemma imKQ (hu : RunsR m C u) :
    RunsR m C (fun a => (u a).imK) := component hu 3

private lemma mulQ {v : α → ℍ} (hu : RunsR m C u) (hv : RunsR m C v) :
    RunsR m C (fun a => u a * v a) := by
  refine mkQ ?_ ?_ ?_ ?_ <;> nc

local instance : NCInner ℍ where
  inner := by
    intro _ _
    refine .clm fun v hv => .clm fun w hw => ?_
    exact ((runsR_ofEquiv linearIsometryEquivTuple.toContinuousLinearEquiv).mp hv).inner
      ((runsR_ofEquiv linearIsometryEquivTuple.toContinuousLinearEquiv).mp hw)
      |>.congr (Filter.Eventually.of_forall fun _ => linearIsometryEquivTuple.inner_map_map ..)

@[nc] theorem RunsR.quat : RunsR m C (fun _ => @Spinor.quat d) :=
  .clm fun _ h => by
    simp only [Spinor.quat_apply]
    nc

@[nc] theorem RunsR.cart : RunsR m C (fun _ => @Spinor.cart d) :=
  .clm fun _ h => by simp only [Spinor.cart_apply]; nc

@[nc] theorem RunsR.ofQuat : RunsR m C (fun _ => @Spinor.ofQuat d) :=
  .clm fun _ h => by simp only [Spinor.ofQuat_apply]; nc

@[nc] theorem RunsR.ofCart : RunsR m C (fun _ => @Spinor.ofCart d) :=
  .clm fun _ h => by simp only [Spinor.ofCart_apply]; nc

@[nc] theorem RunsR.spinor_mul : RunsR m C (fun _ => @Spinor.mul d) :=
  .clm fun _ h => .clm fun _ g =>
    ofQuat.clm_apply (mulQ (quat.clm_apply h) (quat.clm_apply g))

@[nc] theorem RunsR.spinor_one : RunsR m C (fun _ => Spinor.one d) :=
  ofQuat.clm_apply (show RunsR m C (fun _ => (1 : ℍ)) by exact mkQ .one .zero .zero .zero)

@[nc] theorem RunsR.spinor_dot : RunsR m C (fun _ => @Spinor.dot d) :=
  .clm fun _ h => .clm fun _ g => (h.fst.inner g.fst).add (h.snd.inner g.snd)

@[nc] theorem RunsR.halfTurnGen : RunsR m C (fun _ => @Spinor.halfTurnGen d) :=
  .clm fun _ h => h.snd.pair h.fst.neg

@[nc] theorem RunsR.imagQuat : RunsR m C (fun _ => @Spinor.imagQuat d) := by
  unfold Spinor.imagQuat
  split
  · exact .clm fun _ h => (h.ofLp_pi.apply 0).smul (mkQ .zero .zero .zero .one)
  · exact cart
  · exact .zero

@[nc] theorem RunsR.spinor_re : RunsR m C (fun _ => @Spinor.re d) := by
  unfold Spinor.re
  nc

@[nc] theorem RunsR.spinor_im : RunsR m C (fun _ => @Spinor.im d) := by
  unfold Spinor.im
  nc

@[nc] theorem RunsR.spinor_imag : RunsR m C (fun _ => @Spinor.imag d) := by
  unfold Spinor.imag
  nc

@[nc] theorem RunsR.spinor_bar : RunsR m C (fun _ => @Spinor.bar d) := by
  unfold Spinor.bar
  nc

/-! Spinor geometry. -/
open Filter Real

theorem Guarded.sqrt_pos {u : α → ℝ} (h : Guarded C u) :
    Guarded C (fun a => √(u a)) := by
  refine (h.min (Guarded.const one_pos)).mono (h.pos.mono fun a ha => ?_)
  apply le_sqrt_of_sq_le
  rw [sq]
  exact ((mul_le_mul (min_le_left ..) (min_le_right ..) (le_min ha.le zero_le_one) ha.le)).trans
    (mul_one _).le

theorem Guarded.spinor_dot {w : α → Spinor d} (h : Guarded C (fun a => ‖w a‖)) :
    Guarded C (fun a => dot (w a) (w a)) := by
  refine (h.mul h).mono (Eventually.of_forall fun a => ?_)
  rw [dot_self, ← sq, Prod.norm_def]
  rcases max_choice ‖(w a).1‖ ‖(w a).2‖ with e|e <;> rw [e]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

@[nc] theorem RunsR.Spinor_I {w : α → Spinor d}
    (hw : RunsR m C w) :
    RunsR m C (fun a => Spinor.I (w a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.I
  nc

@[nc] theorem NCAt.Spinor_I {w : E → Spinor d}
    (hw : NCAt w x) :
    NCAt (fun a => Spinor.I (w a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.I
  nc

@[nc] theorem RunsR.Spinor_yaw {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => @Spinor.yaw d (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.yaw
  nc

@[nc] theorem NCAt.Spinor_yaw {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => @Spinor.yaw d (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.yaw
  nc

@[nc] theorem RunsR.Spinor_rot {b : α → Biv d} {t : α → ℝ}
    (hb : RunsR m C b) (ht : RunsR m C t) :
    RunsR m C (fun a => Spinor.rot (b a) (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.rot
  nc

@[nc] theorem NCAt.Spinor_rot {b : E → Biv d} {t : E → ℝ}
    (hb : NCAt b x) (ht : NCAt t x) :
    NCAt (fun a => Spinor.rot (b a) (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.rot
  nc

@[nc] theorem RunsR.Spinor_J {w : α → Spinor d}
    (hw : RunsR m C w)
    (h : d = 2 ∨ d = 3) :
    RunsR m C (fun a => Spinor.J (w a)) := by
  rw [funext (J_eq h)]
  nc

@[nc] theorem NCAt.Spinor_J {w : E → Spinor d}
    (hw : NCAt w x)
    (h : d = 2 ∨ d = 3) :
    NCAt (fun a => Spinor.J (w a)) x := by
  rw [funext (J_eq h)]
  nc

@[nc] theorem RunsR.Spinor_toUnit {w : α → Spinor d}
    (hw : RunsR m C w)
    (h : Guarded C (fun a => ‖(w a)‖)) :
    RunsR m C (fun a => Spinor.toUnit (w a)) := by
  unfold Spinor.toUnit
  nc [h.spinor_dot.sqrt_pos.norm]

@[nc] theorem NCAt.Spinor_toUnit {w : E → Spinor d}
    (hw : NCAt w x)
    (h : (w x) ≠ 0) :
    NCAt (fun a => Spinor.toUnit (w a)) x := by
  unfold Spinor.toUnit
  nc [(dot_self_pos h).ne', (Real.sqrt_pos_of_pos (dot_self_pos h)).ne']

@[nc] theorem RunsR.Spinor_frame (hd : d = 2 ∨ d = 3) {w : α → Spinor d}
    (hw : RunsR m C w)
    (h : Guarded C (fun a => ‖(w a)‖)) :
    RunsR m C (fun a => Spinor.frame (w a)) := by
  refine RunsR.congr ?_ (h.pos.mono fun _ h => (frame_eq hd (norm_pos_iff.mp h)).symm)
  nc [h.spinor_dot.norm]

@[nc] theorem NCAt.Spinor_frame (hd : d = 2 ∨ d = 3) {w : E → Spinor d}
    (hw : NCAt w x)
    (h : (w x) ≠ 0) :
    NCAt (fun a => Spinor.frame (w a)) x := by
  refine NCAt.congr ?_ ((hw.continuousAt.eventually_ne h).mono fun _ h => (frame_eq hd h).symm)
  nc [(dot_self_pos h).ne']

@[nc] theorem RunsR.Spinor_pole (hd : d = 2 ∨ d = 3) {w : α → Spinor d}
    (hw : RunsR m C w)
    (h : Guarded C (fun a => ‖(w a)‖)) :
    RunsR m C (fun a => Spinor.pole (w a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.pole
  nc

@[nc] theorem NCAt.Spinor_pole (hd : d = 2 ∨ d = 3) {w : E → Spinor d}
    (hw : NCAt w x)
    (h : (w x) ≠ 0) :
    NCAt (fun a => Spinor.pole (w a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Spinor.pole
  nc

@[nc] theorem RunsR.Spinor_shortest {u : α → V d} {v : α → V d}
    (hu : RunsR m C u) (hv : RunsR m C v)
    (h : Guarded C (fun a => 1 + ⟪(u a), (v a)⟫)) :
    RunsR m C (fun a => Spinor.shortest (u a) (v a)) := by
  unfold Spinor.shortest
  nc [((Guarded.const zero_lt_two).mul h).sqrt_pos.norm]

@[nc] theorem NCAt.Spinor_shortest {u : E → V d} {v : E → V d}
    (hu : NCAt u x) (hv : NCAt v x)
    (h : 0 < 1 + ⟪u x, v x⟫) :
    NCAt (fun a => Spinor.shortest (u a) (v a)) x := by
  unfold Spinor.shortest
  have p := mul_pos zero_lt_two h
  nc [p.ne', (Real.sqrt_pos_of_pos p).ne']

@[nc] theorem RunsR.Spinor_meridian {p : α → Biv d}
    (hp : RunsR m C p)
    (h : Guarded C (fun a => 1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.north d, (p a)⟫)) :
    RunsR m C (fun a => Spinor.meridian (p a)) := by
  unfold Spinor.meridian
  split <;> nc

@[nc] theorem NCAt.Spinor_meridian {p : E → Biv d}
    (hp : NCAt p x)
    (h : 0 < 1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.north d, p x⟫) :
    NCAt (fun a => Spinor.meridian (p a)) x := by
  unfold Spinor.meridian
  split <;> nc

end

open Geographic

/-! ## Center -/

@[nc] theorem RunsR.Center_pair1 : RunsR m C (fun _ => Center.pair1 d) := by
  unfold Center.pair1
  split <;> nc

@[nc] theorem RunsR.Center_pair2 : RunsR m C (fun _ => Center.pair2 d) := by
  unfold Center.pair2
  split <;> nc

@[nc] theorem RunsR.Center_pack : RunsR m C (fun _ => Center.pack d) := by
  unfold Center.pack
  split <;> nc

@[nc] theorem RunsR.Center_meridian : RunsR m C (fun _ => Center.meridian d) := by
  unfold Center.meridian
  split <;> nc

@[nc] theorem RunsR.Center_equator : RunsR m C (fun _ => Center.equator d) := by
  unfold Center.equator
  split <;> nc

@[nc] theorem RunsR.Center_rev : RunsR m C (fun _ => Center.rev d) := by
  unfold Center.rev
  split <;> nc

@[nc] theorem RunsR.Center_incl : RunsR m C (fun _ => Center.incl) := by
  unfold Center.incl
  nc

private lemma pack1 {f : α → V 1} (h : RunsR m C (fun a => f a 0)) : RunsR m C f :=
  .vector (fun | 0 => h)

private lemma pack2 {f : α → V 2}
    (h : RunsR m C (fun a => f a 0)) (k : RunsR m C (fun a => f a 1)) : RunsR m C f :=
  .vector (fun | 0 => h | 1 => k)

@[nc] theorem RunsR.Center_toQP :
    RunsR m C (fun _ => (Center.toQP d).toContinuousLinearMap) := by
  refine .clm fun z hz => ?_
  match d with
  | 2 => exact .pair (pack1 hz.fst) (pack1 hz.snd)
  | 3 => exact .pair (pack2 hz.fst.fst hz.snd.fst) (pack2 hz.fst.snd hz.snd.snd)
  | 0 | 1 | _+4 => exact hz

@[nc] theorem RunsR.Center_toQP_symm :
    RunsR m C (fun _ => (Center.toQP d).symm.toContinuousLinearMap) := by
  refine .clm fun z hz => ?_
  match d with
  | 2 => exact .pair (hz.fst.ofLp_pi.apply 0) (hz.snd.ofLp_pi.apply 0)
  | 3 =>
    exact .pair (.pair (hz.fst.ofLp_pi.apply 0) (hz.snd.ofLp_pi.apply 0))
      (.pair (hz.fst.ofLp_pi.apply 1) (hz.snd.ofLp_pi.apply 1))
  | 0 | 1 | _+4 => exact hz

@[nc] theorem RunsR.Center_qq : RunsR m C (fun _ => Center.qq d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.qq
  nc

@[nc] theorem RunsR.Center_pp : RunsR m C (fun _ => Center.pp d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.pp
  nc

@[nc] theorem RunsR.Center_area {c : α → Center d}
    (hc : RunsR m C c) :
    RunsR m C (fun a => Center.area d (c a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.area
  nc

@[nc] theorem NCAt.Center_area {c : E → Center d}
    (hc : NCAt c x) :
    NCAt (fun a => Center.area d (c a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.area
  nc

@[nc] theorem RunsR.Center_scaleP {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => Center.scaleP d (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.scaleP
  nc

@[nc] theorem NCAt.Center_scaleP {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => Center.scaleP d (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Center.scaleP
  nc

/-! ## Rays -/

variable {n : ℕ}

@[nc] theorem RunsR.Geographic_front : RunsR m C (fun _ => Geographic.front d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.front
  nc

@[nc] theorem RunsR.Geographic_east : RunsR m C (fun _ => Geographic.east d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.east
  nc

@[nc] theorem RunsR.Geographic_revRay : RunsR m C (fun _ => Geographic.revRay d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.revRay
  nc

@[nc] theorem RunsR.Geographic_revRays : RunsR m C (fun _ => Geographic.revRays d) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.revRays
  nc

@[nc] theorem RunsR.Geographic_totalJ {r : α → Rays d}
    (hr : RunsR m C r) :
    RunsR m C (fun a => totalJ (r a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.totalJ
  nc

@[nc] theorem NCAt.Geographic_totalJ {r : E → Rays d}
    (hr : NCAt r x) :
    NCAt (fun a => totalJ (r a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.totalJ
  nc

@[nc] theorem RunsR.Geographic_mapRay {f : α → V d →L[ℝ] V n}
    (hf : RunsR m C f) :
    RunsR m C (fun a => mapRay (f a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.mapRay
  nc

@[nc] theorem NCAt.Geographic_mapRay {f : E → V d →L[ℝ] V n}
    (hf : NCAt f x) :
    NCAt (fun a => mapRay (f a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.mapRay
  nc

@[nc] theorem RunsR.Geographic_mapRays {f : α → V d →L[ℝ] V n}
    (hf : RunsR m C f) :
    RunsR m C (fun a => mapRays (f a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.mapRays
  nc

@[nc] theorem NCAt.Geographic_mapRays {f : E → V d →L[ℝ] V n}
    (hf : NCAt f x) :
    NCAt (fun a => mapRays (f a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.mapRays
  nc

@[nc] theorem RunsR.Geographic_rotate {R : α → V d →L[ℝ] V d}
    (hR : RunsR m C R) :
    RunsR m C (fun a => rotate (R a)) := hR.Geographic_mapRays

@[nc] theorem NCAt.Geographic_rotate {R : E → V d →L[ℝ] V d}
    (hR : NCAt R x) :
    NCAt (fun a => rotate (R a)) x := hR.Geographic_mapRays

@[nc] theorem RunsR.Geographic_scaleRay {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => scaleRay d (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.scaleRay
  nc

@[nc] theorem NCAt.Geographic_scaleRay {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => scaleRay d (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.scaleRay
  nc

@[nc] theorem RunsR.Geographic_scaleRays {t : α → ℝ}
    (ht : RunsR m C t) :
    RunsR m C (fun a => scaleRays d (t a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.scaleRays
  nc

@[nc] theorem NCAt.Geographic_scaleRays {t : E → ℝ}
    (ht : NCAt t x) :
    NCAt (fun a => scaleRays d (t a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.scaleRays
  nc

@[nc] theorem RunsR.Geographic_stereoDen {q : α → V d}
    (hq : RunsR m C q) :
    RunsR m C (fun a => stereoDen (q a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoDen
  nc

@[nc] theorem NCAt.Geographic_stereoDen {q : E → V d}
    (hq : NCAt q x) :
    NCAt (fun a => stereoDen (q a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoDen
  nc

private theorem stereoDen_one (q : V d) : 1 ≤ stereoDen q :=
  le_add_of_nonneg_right (by positivity)

@[local nc] private theorem stereoDen_guard (q : α → V d) :
    Guarded C (fun a => ‖stereoDen (q a)‖) :=
  (Guarded.const one_pos).mono (Filter.Eventually.of_forall fun _ =>
    (stereoDen_one _).trans (le_abs_self _))

private theorem stereoDen_ne (q : V d) : stereoDen q ≠ 0 :=
  (one_pos.trans_le (stereoDen_one q)).ne'

@[nc] theorem RunsR.Geographic_stereoDir {q : α → V (d - 1)}
    (hq : RunsR m C q) :
    RunsR m C (fun a => stereoDir d (q a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoDir
  nc

@[nc] theorem NCAt.Geographic_stereoDir {q : E → V (d - 1)}
    (hq : NCAt q x) :
    NCAt (fun a => stereoDir d (q a)) x := by
  unfold Geographic.stereoDir
  nc [stereoDen_ne (q x)]

@[nc] theorem RunsR.Geographic_stereoQ {v : α → V d}
    (hv : RunsR m C v)
    (h : Guarded C (fun a => ‖1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0, (v a)⟫‖)) :
    RunsR m C (fun a => stereoQ (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoQ
  nc

@[nc] theorem NCAt.Geographic_stereoQ {v : E → V d}
    (hv : NCAt v x)
    (h : 1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0, (v x)⟫ ≠ 0) :
    NCAt (fun a => stereoQ (v a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoQ
  nc

@[nc] theorem RunsR.Geographic_stereo {c : α → Center d}
    (hc : RunsR m C c) :
    RunsR m C (fun a => stereo (c a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereo
  nc

@[nc] theorem NCAt.Geographic_stereo {c : E → Center d}
    (hc : NCAt c x) :
    NCAt (fun a => stereo (c a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereo
  nc

@[nc] theorem RunsR.Geographic_stereoInv {v : α → Ray d}
    (hv : RunsR m C v)
    (h : Guarded C (fun a => ‖1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0, (v a).1⟫‖)) :
    RunsR m C (fun a => stereoInv (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.stereoInv
  nc

@[nc] theorem NCAt.Geographic_stereoInv {v : E → Ray d}
    (hv : NCAt v x)
    (h : 1 + ⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0, (v x).1⟫ ≠ 0) :
    NCAt (fun a => stereoInv (v a)) x := by
  unfold Geographic.stereoInv
  nc [stereoDen_ne (stereoQ (v x).1)]

/-! ## Geographic chart -/

@[nc] theorem RunsR.Geographic_frame {θ : α → ℝ} {p : α → ℝ}
    (hθ : RunsR m C θ) (hp : RunsR m C p) :
    RunsR m C (fun a => frame d (θ a) (p a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.frame
  nc

@[nc] theorem NCAt.Geographic_frame {θ : E → ℝ} {p : E → ℝ}
    (hθ : NCAt θ x) (hp : NCAt p x) :
    NCAt (fun a => frame d (θ a) (p a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.frame
  nc

@[nc] theorem RunsR.Geographic_attFrame {s : α → Center d}
    (hs : RunsR m C s) :
    RunsR m C (fun a => attFrame (s a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attFrame
  nc

@[nc] theorem NCAt.Geographic_attFrame {s : E → Center d}
    (hs : NCAt s x) :
    NCAt (fun a => attFrame (s a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attFrame
  nc

@[nc] theorem RunsR.Geographic_attBodyJ {s : α → Center d} {u : α → ℝ}
    (hs : RunsR m C s) (hu : RunsR m C u)
    (h : Guarded C (fun a => ‖Real.cos (Center.pair2 d (s a)).1‖)) :
    RunsR m C (fun a => attBodyJ (s a) (u a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attBodyJ
  nc

@[nc] theorem NCAt.Geographic_attBodyJ {s : E → Center d} {u : E → ℝ}
    (hs : NCAt s x) (hu : NCAt u x)
    (h : Real.cos (Center.pair2 d (s x)).1 ≠ 0) :
    NCAt (fun a => attBodyJ (s a) (u a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attBodyJ
  nc

@[nc] theorem RunsR.Geographic_attJ {s : α → Center d} {u : α → ℝ}
    (hs : RunsR m C s) (hu : RunsR m C u)
    (h : Guarded C (fun a => ‖Real.cos (Center.pair2 d (s a)).1‖)) :
    RunsR m C (fun a => attJ (s a) (u a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attJ
  nc

@[nc] theorem NCAt.Geographic_attJ {s : E → Center d} {u : E → ℝ}
    (hs : NCAt s x) (hu : NCAt u x)
    (h : Real.cos (Center.pair2 d (s x)).1 ≠ 0) :
    NCAt (fun a => attJ (s a) (u a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.attJ
  nc

@[nc] theorem RunsR.Geographic_full {s : α → Center d} {c : α → Center d}
    (hs : RunsR m C s) (hc : RunsR m C c)
    (h : Guarded C (fun a => ‖Real.cos (Center.pair2 d (s a)).1‖)) :
    RunsR m C (fun a => full (s a) (c a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.full
  nc

@[nc] theorem NCAt.Geographic_full {s : E → Center d} {c : E → Center d}
    (hs : NCAt s x) (hc : NCAt c x)
    (h : Real.cos (Center.pair2 d (s x)).1 ≠ 0) :
    NCAt (fun a => full (s a) (c a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.full
  nc

private lemma reduce_eq (hd : d ≠ 3) (θ j u : ℝ) :
    reducedAtt d θ j u = Center.pack d ((θ, j), 0) := by
  unfold reducedAtt Center.pack
  split
  · rfl
  · contradiction
  · rfl

private lemma pair2_eq (hd : d ≠ 3) (s : Center d) : Center.pair2 d s = 0 := by
  unfold Center.pair2
  split
  · contradiction
  · rfl

private lemma ratio {u j : ℝ} (h : |u| < |j|) : -1 < u / j ∧ u / j < 1 :=
  abs_lt.mp (by rw [abs_div]; exact (div_lt_one ((abs_nonneg _).trans_lt h)).mpr h)

@[nc] theorem RunsR.Geographic_reducedAtt {θ : α → ℝ} {j : α → ℝ} {u : α → ℝ}
    (hθ : RunsR m C θ) (hj : RunsR m C j) (hu : RunsR m C u)
    (h : d = 3 → Guarded C (fun a => ‖(j a)‖)) :
    RunsR m C (fun a => reducedAtt d (θ a) (j a) (u a)) := by
  by_cases hd : d = 3
  · unfold reducedAtt
    nc [h hd]
  · simp only [reduce_eq hd]
    nc

@[nc] theorem NCAt.Geographic_reducedAtt {θ : E → ℝ} {j : E → ℝ} {u : E → ℝ}
    (hθ : NCAt θ x) (hj : NCAt j x) (hu : NCAt u x)
    (h : d = 3 → |u x| < |j x|) :
    NCAt (fun a => reducedAtt d (θ a) (j a) (u a)) x := by
  by_cases hd : d = 3
  · have ne := abs_pos.mp ((abs_nonneg _).trans_lt (h hd))
    obtain ⟨lo, hi⟩ := ratio (h hd)
    unfold reducedAtt
    nc [lo.ne', hi.ne]
  · simp only [reduce_eq hd]
    nc

private lemma cos_ne (θ : ℝ) {j : ℝ} {c : Center d} (h : ReducedOK j c) :
    Real.cos (Center.pair2 d (reducedAtt d θ j (Center.area d c))).1 ≠ 0 := by
  by_cases hd : d = 3
  · obtain ⟨lo, hi⟩ := ratio (h hd)
    subst d
    change Real.cos (Real.arcsin _) ≠ 0
    rw [Real.cos_arcsin]
    exact (Real.sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_sq' lo hi).trans_le (one_pow _).le))).ne'
  · rw [pair2_eq hd, Prod.fst_zero, Real.cos_zero]
    exact one_ne_zero

@[nc] theorem NCAt.Geographic_reduced {θ j : E → ℝ} {c : E → Center d}
    (hθ : NCAt θ x) (hj : NCAt j x) (hc : NCAt c x)
    (h : ReducedOK (j x) (c x)) :
    NCAt (fun a => reduced (θ a) (j a) (c a)) x :=
  .Geographic_full (.Geographic_reducedAtt hθ hj hc.Center_area h) hc (cos_ne _ h)

@[nc] theorem NCAt.Geographic_lift {w : E → Spinor d} {c : E → Center d}
    (hw : NCAt w x) (hc : NCAt c x) (hd : d = 2 ∨ d = 3)
    (h : LiftOK (w x) (c x)) :
    NCAt (fun a => Geographic.lift (w a) (c a)) x := by
  unfold Geographic.lift
  nc [h.1, h.2]

/-! ## Reading primitives -/

@[nc] theorem RunsR.Geographic_latitude {v : α → V d}
    (hv : RunsR m C v) :
    RunsR m C (fun a => latitude (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.latitude
  nc

@[nc] theorem NCAt.Geographic_latitude {v : E → V d}
    (hv : NCAt v x)
    (h : |⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 2, v x⟫| < 1) :
    NCAt (fun a => latitude (v a)) x := by
  unfold Geographic.latitude
  nc [(abs_lt.mp h).1.ne', (abs_lt.mp h).2.ne]

@[nc] theorem RunsR.Geographic_longitude {θ : α → ℝ} {v : α → V d}
    (hθ : RunsR m C θ) (hv : RunsR m C v)
    (h : Guarded C (fun a => ‖⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0,
      OAI.MathematicalPhysics.NewtonianGravity.azimuth d (-(θ a)) (v a)⟫‖)) :
    RunsR m C (fun a => longitude (θ a) (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.longitude
  nc

@[nc] theorem NCAt.Geographic_longitude {θ : E → ℝ} {v : E → V d}
    (hθ : NCAt θ x) (hv : NCAt v x)
    (h : ⟪OAI.MathematicalPhysics.NewtonianGravity.axis d 0,
      OAI.MathematicalPhysics.NewtonianGravity.azimuth d (-(θ x)) (v x)⟫ ≠ 0) :
    NCAt (fun a => longitude (θ a) (v a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.longitude
  nc

@[nc] theorem RunsR.Geographic_geoFrame {v : α → V d}
    (hv : RunsR m C v)
    (h : Guarded C (fun a => ‖OAI.MathematicalPhysics.NewtonianGravity.spin
      (OAI.MathematicalPhysics.NewtonianGravity.north d) (v a)‖)) :
    RunsR m C (fun a => geoFrame (v a)) := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.geoFrame
  nc

@[nc] theorem NCAt.Geographic_geoFrame {v : E → V d}
    (hv : NCAt v x)
    (h : OAI.MathematicalPhysics.NewtonianGravity.spin (OAI.MathematicalPhysics.NewtonianGravity.north
      d) (v x) ≠ 0) :
    NCAt (fun a => geoFrame (v a)) x := by
  unfold OAI.MathematicalPhysics.NewtonianGravity.Geographic.geoFrame
  nc

@[nc] theorem RunsR.Spinor_cayley {b : α → Biv d}
    (hb : RunsR m C b) :
    RunsR m C (fun a => Spinor.cayley (b a)) := by
  have h : Guarded C (fun a => 1 + ‖b a‖ ^ 2) :=
    (Guarded.const one_pos).mono (Filter.Eventually.of_forall fun _ =>
      le_add_of_nonneg_right (sq_nonneg _))
  unfold Spinor.cayley
  nc [h.sqrt_pos.norm]

@[nc] theorem NCAt.Spinor_cayley {b : E → Biv d}
    (hb : NCAt b x) :
    NCAt (fun a => Spinor.cayley (b a)) x := by
  have h : 0 < 1 + ‖b x‖ ^ 2 := by positivity
  unfold Spinor.cayley
  nc [h.ne', (Real.sqrt_pos_of_pos h).ne']

end OAI.MathematicalPhysics.NewtonianGravity.NC
