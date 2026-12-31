module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Glider flights: kernel on the central glider

At the pole pitch in the quiet geometry we express the kernel as
an exact plane Gram matrix. We use the Gaussian moving chart along
the glider, where we need only the moving velocity jet to first
order. In these coordinates:

* the normal entry of the shared Jacobi column comes from Gaussian
  normalization and the pitch label;
* orthogonality determines the conjugate-null entry;
* we integrate the Y entry using the plane velocity jet.

This is also where the free shift calibration of the gauge is used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal throughout; use standing assumptions also for ancillary lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Geod DSL T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix

-- Faster synthesizer paths

attribute [local instance 1001] AddCommGroup.toAddCommMonoid DivisionSemiring.toSemiring

open Filter Set Meter

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [Zoom]
variable [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [ElemTheory]
variable [SolveTheory] [Geod.Theory] [J.PlaneTheory]

open scoped KSolve PairLift

variable (c : Tower)

abbrev pitch := c.d.p
abbrev hinge := c.d.pivot false
abbrev canon := c.y false
abbrev gate := c.b.gauss c.pitch
abbrev linear := c.b.moving c.pitch
abbrev move := c.b.moveChart c.pitch
abbrev vel := c.b.vMoving c.pitch
abbrev field := c.b.gMoving c.pitch

theorem valid_plane : c.plane.Valid c.w :=
  c.flown.planes c.pole.quiet

/-! ## Moving coordinates -/

def linMap : K4 →ₗ[K] K4 where
  toFun := c.linear
  map_add' x y := by
    simp only [linear, Spine.moving,Pi.add_apply,Pi.single_add, add_smul]
    abel
  map_smul' a x := by
    simp only [linear, Spine.moving,Pi.smul_apply,RingHom.id_apply,
      smul_add, smul_assoc, Pi.single_smul]

theorem linear_hol (x) : HolAt c.linear x :=
  HolAt.id.linear c.linMap

theorem linear_dif (x v) : difZ c.linear x v = c.linear v :=
  (HasDifZ.id.linear c.linMap).difZ

theorem linear_n (x) : c.linear x 2 = x 2 := by
  simp [linear,Spine.moving,Spine.dirY,Spine.dirU,Spine.drift]
  rfl

theorem linear_s (x) : c.linear x 3 = x 3 := by
  simp [linear,Spine.moving,Spine.dirY,Spine.dirU,Spine.drift]
  rfl

theorem linear₂ : c.linear (axis 2) = axis 2 := by
  simp [linear,Spine.moving,axis]

theorem linear₀ : c.linear (axis 0) = c.b.dirY c.pitch := by
  simp [linear,Spine.moving,axis]

def Strip (x : K4) : Prop := |x 2| < c.b.near

theorem strip {x} (hx : x 2 = 0) : c.Strip x := by
  rw [Strip,hx,abs_zero]; exact c.near.pos

variable {x : K4}

namespace Strip
variable {c} (h : c.Strip x)
include h

theorem dom : (c.pitch,x) ∈ c.b.gdom := ⟨c.pole.near,h⟩

theorem linear_dom : c.Strip (c.linear x) := by rwa [Strip,c.linear_n]

theorem gate_hol : HolAt c.gate x :=
  (c.reg.gauss_reg.atZ h.dom).comp (f := fun y => (c.pitch,y))
    (.pair (.const _) .id)

theorem hol : HolAt c.move x :=
  h.linear_dom.gate_hol.comp (c.linear_hol x)

theorem vel_hol : HolAt c.vel x :=
  (c.flown.velocity.atZ h.dom).comp (f := fun y => (c.pitch,y))
    (.pair (.const _) .id)

theorem pull_eq : c.field x = T.Glide.pull c.b.g c.move x :=
  (pull_comp _ h.linear_dom.gate_hol (c.linear_hol x)).symm

theorem pair_eq (u v) :
    pair (c.field x) u v =
      pair (c.b.g (c.move x)) (difZ c.move x u) (difZ c.move x v) := by
  rw [h.pull_eq,T.Glide.pull,Jacobian.pair_conj,jac_mulVec h.hol,jac_mulVec h.hol]

theorem det : (jac c.move x).det ≠ 0 := by
  have d : (c.field x).det < 0 := (c.flown.mild h.dom).det
  rw [h.pull_eq,T.Glide.pull,Matrix.det_mul] at d
  exact right_ne_zero_of_mul d.ne

theorem linear_det : (jac c.linear x).det ≠ 0 := by
  have d : (jac (c.gate ∘ c.linear) x).det ≠ 0 := h.det
  rw [jac_comp h.linear_dom.gate_hol (c.linear_hol _),Matrix.det_mul] at d
  exact right_ne_zero_of_mul d

theorem inj : Function.Injective (difZ c.move x) := by
  intro v w e
  rw [← jac_mulVec h.hol, ← jac_mulVec h.hol] at e
  have j := congrArg ((jac c.move x)⁻¹ *ᵥ ·) e
  simpa only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ h.det.isUnit,
    Matrix.one_mulVec] using j

theorem move_dif (v) :
    difZ c.move x v = difZ c.gate (c.linear x) (c.linear v) := by
  have d := h.linear_dom.gate_hol.difZ_comp (c.linear_hol _) v
  rw [c.linear_dif] at d
  exact d

theorem dirY : difZ c.move x (axis 0) = c.b.dirY c.pitch := by
  rw [h.move_dif,c.linear₀]
  refine (difZ_congr_line ?_).trans (difZ_id (c.gate (c.linear x)) _)
  refine Eventually.of_forall fun t => ?_
  rw [slide_offset (c.b.dirY c.pitch) rfl rfl,
      slide_offset (c.b.dirY c.pitch) rfl rfl]
  exact c.reg.gauss_slide h.linear_dom.dom _ _

end Strip

/-- Canonical wing of gliders in moving coordinates of the pole plane. -/
def back (a : Coord K) : K4 :=
  (jac c.linear 0)⁻¹ *ᵥ c.b.ungauss c.pitch (c.canon a)

theorem linear_back (a) :
    c.linear (c.back a) = c.b.ungauss c.pitch (c.canon a) := by
  rw [← c.linear_dif 0, ← jac_mulVec (c.linear_hol _),back,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
        (c.strip (x := 0) rfl).linear_det.isUnit, Matrix.one_mulVec]

theorem canon_gap (a) : |c.canon a 2 - c.pitch| < c.b.near / 2 := by
  have h : |c.canon a 2 - c.b.p₀| < c.b.quiet := (c.y_local false a).quiet
  have j : |c.pitch - c.b.p₀| < c.b.quiet := c.pole.quiet
  pairlift [h,j,c.reg.quiet_small]

theorem canon_dom (a) : (c.pitch,c.canon a) ∈ c.b.udom :=
  ⟨c.pole.near,(c.canon_gap a).trans (half_lt_self c.near.pos)⟩

theorem back_strip (a) : c.Strip (c.back a) := by
  rw [Strip,← c.linear_n (c.back a),c.linear_back]
  pairlift [c.reg.ungauss_n (c.canon_dom a),c.canon_gap a]

theorem move_back (a) : c.move (c.back a) = c.canon a := by
  change c.b.gauss c.pitch (c.linear (c.back a)) = _
  rw [c.linear_back,c.reg.gauss_ungauss (c.canon_dom a)]

theorem back_hol (a) : HolAt c.back a :=
  (HolAt.const _).mulVecZ ((c.reg.ungauss_reg.atZ (c.canon_dom a)).comp
    (f := fun x => (c.pitch,c.canon x)) (.pair (.const _) (c.y_hol _ _)))

theorem back_reg : Adapted (c.fee 614 + c.w) span c.back := by
  have j := c.reg.ungauss_reg.comp
    ((ShiftRate.const c.pitch).pair (c.y_reg false))
    (fun a _ => c.canon_dom a) c.width
  exact ⟨(LiftsOn.const _).mulVec j.lifts,
    fun a ha => (Hol.const _).mulVecZ (j.hol _ ha)⟩

theorem back_col (a v) :
    difZ c.move (c.back a) (difZ c.back a v) = difZ c.canon a v := by
  rw [← (c.back_strip a).hol.difZ_comp (c.back_hol a), funext c.move_back]

theorem back_time (a) :
    difZ c.back a (0,1) = c.vel (c.back a) := by
  apply (c.back_strip a).inj
  rw [c.back_col]
  change difZ (c.y false) _ _ = difZ c.move _ ((jac c.move _)⁻¹ *ᵥ c.b.vel (c.move _))
  rw [c.y_time,c.move_back,← jac_mulVec (c.back_strip a).hol,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (c.back_strip a).det.isUnit,
      Matrix.one_mulVec, show side false = 1 by rfl, one_smul]

/-- The variational equation in this chart. -/
theorem back_der (a v) :
    HasDifZ (fun t => difZ c.back (a.1,t) v) a.2 1
      (difZ c.vel (c.back a) (difZ c.back a v)) := by
  have d := partial_time (c.back_hol a) v
  rwa [funext c.back_time,(c.back_strip a).vel_hol.difZ_comp (c.back_hol a)] at d

/-! ## On the moving axis -/

theorem transverse {f : K4 → K} (s : K) (hx : x 2 = 0)
    (h : HolAt f x) (e : ∀ y, y 2 = 0 → f y = s) (v : K4) :
    difZ f x v = v 2 * difZ f x (axis 2) := by
  let u := v - v 2 • axis 2
  have z : u 2 = 0 := by simp [u,axis]
  have d : difZ f x u = 0 :=
    (difZ_congr_line (Eventually.of_forall fun t => e (x + t • u)
      (by rw [Pi.add_apply,Pi.smul_apply,z,hx,smul_zero,add_zero]))).trans
        (difZ_const s x u)
  unfold u at d
  rwa [h.difZ_dir_sub,h.difZ_dir_smul,sub_eq_zero, smul_eq_mul] at d

section
variable (hx : x 2 = 0)
include hx

theorem along : c.b.Along c.pitch x :=
  c.flown.along c.pole.quiet hx

theorem moving_vel : c.vel x = axis 3 := (c.along hx).vel

theorem vel_der (v) :
    difZ c.vel x v 0 = v 2 * (difZ c.plane.W (x 3) 1 / c.plane.ξ (x 3)) := by
  have h := (c.strip hx).vel_hol
  rw [← h.difZ_apply, transverse 0 hx (h.apply 0)]
  · exact congrArg (v 2 * ·) (c.along hx).dn_y
  · intro y hy; rw [c.moving_vel hy]; rfl

theorem pitch_der (v) :
    difZ c.move x v 2 = v 2 * -(c.plane.ξ (x 3))⁻¹ := by
  have h := c.strip hx
  have z := (c.linear_n x).trans hx
  rw [h.move_dif, ← h.linear_dom.gate_hol.difZ_apply,
      transverse c.pitch z (h.linear_dom.gate_hol.apply 2)
        (fun _ y => c.reg.advance_gauss_p_of c.pole.near y), c.linear_n,
      ← c.linear_s x]
  exact congrArg (v 2 * ·) (c.reg.gauss_ξ h.linear_dom.dom z)

theorem moving_axis : c.b.Axis c.pitch x :=
  c.flown.axis c.pole.near hx

theorem field_n (v) : (c.field x *ᵥ v) 2 = v 2 := by
  have n : c.field x 2 = Pi.single 2 1 := c.flown.row (c.strip hx).dom
  rw [Matrix.mulVec,n,single_dotProduct,one_mul]

theorem field_s (v) : (c.field x *ᵥ v) 3 = v 1 := by
  have s : (c.field x).IsSymm := c.flown.symm (c.strip hx).dom
  have r : c.field x 3 = Pi.single 1 1 := by
    ext i
    rw [s.apply i 3]
    fin_cases i
    · exact (c.moving_axis hx).ys
    · exact (c.moving_axis hx).us
    · exact congrFun (c.flown.row (c.strip hx).dom) 3
    · exact (c.moving_axis hx).ss
  rw [Matrix.mulVec,r,single_dotProduct,one_mul]

theorem field_y {v : K4} (hv : v 1 = 0) :
    (c.field x *ᵥ v) 0 = c.plane.A (x 3) ^ 2 * v 0 := by
  have s : (c.field x).IsSymm := c.flown.symm (c.strip hx).dom
  have e₀ : c.field x 0 0 = c.plane.A (x 3) ^ 2 := (c.moving_axis hx).yy
  have e₃ : c.field x 0 3 = 0 := (c.moving_axis hx).ys
  have e₂ : c.field x 0 2 = 0 :=
    (s.apply 2 0).trans (congrFun (c.flown.row (c.strip hx).dom) 0)
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four,hv,e₀,e₂,e₃]
  ring

theorem field_radial (v) :
    pair (c.field x) v (axis 3) = v 1 := by
  have s : (c.field x).IsSymm := c.flown.symm (c.strip hx).dom
  rw [pair_symm s,pair,axis,single_dotProduct,one_mul,c.field_s hx]

theorem field_gram {u v : K4} (hu : u 1 = 0) (hv : v 1 = 0) :
    pair (c.field x) u v =
      u 2 * v 2 + c.plane.A (x 3)^2 * u 0 * v 0 := by
  rw [pair,dotProduct,Fin.sum_univ_four,hu,c.field_n hx,c.field_s hx,c.field_y hx hv,hv]
  ring

end

/-! ## Using these coordinates for the kernel -/

theorem mate_canon (a) : c.y true a = c.mate (c.canon a) := by
  have g := (c.start_local false a.1).near
  have k : c.b.Near ((T.Glide.flip (c.d.start false a.1)) 2) := g
  rw [y,c.start_mate,canon,y,mate,c.reg.advance_deck k _ c.deck]
  simp only [side,Wing.sign,neg_mul,one_mul]
  rw [c.reg.advance_flip g]
  rfl

theorem mate_dif (a v) :
    difZ (c.y true) a v = T.Glide.flip (difZ c.canon a v) := by
  rw [funext c.mate_canon]
  exact (((((c.y_hol false a).hasDifZ v).linear Spine.pilotFlip).add (.const c.offset)).difZ.trans (add_zero _))

theorem y_pair (e a u v) :
    pair (c.b.g (c.y e a)) (difZ (c.y e) a u) (difZ (c.y e) a v) =
      pair (c.field (c.back a)) (difZ c.back a u) (difZ c.back a v) := by
  rw [(c.back_strip a).pair_eq,c.back_col,c.back_col,c.move_back]
  cases e
  · rfl
  · rw [c.mate_canon,c.mate_dif,c.mate_dif,c.mate_pair (c.y_local false a).band]

variable {c} {a : Coord K} {l : Launch K}

theorem Port.quiet_pair (p : c.Port a) (e u v) :
    c.area⁻¹ * pair (c.sheet e c.g0 a)
        (difZ (c.unit e c.g0).Z a u) (difZ (c.unit e c.g0).Z a v) =
      pair (c.field (c.back a)) (difZ c.back a u) (difZ c.back a v) := by
  have z := p.exact_Z e
  have h := c.reg.pilot_chart (c.y_local e a).band
  rw [sheet,eq_of_eventuallyEq_nhdsZ z,difZ_congr z,difZ_congr z,
      ← c.y_pair e,c.b.pilot_cart_pair,jac_mulVec h,jac_mulVec h]
  unfold prow
  rw [h.difZ_comp (c.y_hol e a),h.difZ_comp (c.y_hol e a)]

def bar (c : Tower) (l : Launch K) (i t) :=
  difZ c.back (l,t) (c.post l i)

theorem post_zero (c : Tower) (l) : c.post l 0 = step 2 :=
  Prod.ext axle_eq rfl

theorem post_one (c : Tower) (l) :
    c.post l 1 = c.b.cz (-l 2) • step 0 + c.b.ct (-l 2) • step 1 := by
  change (c.spoke l,0) = _
  simp only [step,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  congr 1
  ext i; fin_cases i <;> simp [spoke,ratio]

theorem Port.entry (p : c.Port a) (e i j) :
    c.kernel e c.g0 a.1 a.2 i j =
      pair (c.field (c.back a)) (c.bar a.1 i a.2) (c.bar a.1 j a.2) :=
  p.quiet_pair e _ _

/-! ## A launch on the pole fiber -/

def Center (c : Tower) (l : Launch K) := -l 2 = c.pitch

abbrev angle (c : Tower) (t : K) := c.hinge + t

namespace Center
open scoped KArith
variable (h : c.Center l)
include h

theorem eq : -l 2 = c.pitch := h

theorem zone : c.Zone l := by
  rw [Zone,level,h.eq,pitch, Kit.p,c.x_zero, abs_zero]
  karith [c.tip_pos]

theorem base : c.Port (l,0) := h.zone.port

theorem canon_pitch (t) : c.canon (l,t) 2 = c.pitch :=
  (Zone.y_p (a := (l,t)) false h.zone).trans h.eq

theorem axis_n (t) : c.back (l,t) 2 = 0 := by
  rw [← c.linear_n (c.back _),c.linear_back]
  simpa only [h.canon_pitch,sub_self,abs_zero,zero_div,sub_zero,
    abs_nonpos_iff] using c.reg.ungauss_n (c.canon_dom (l,t))

theorem axis_s (t) : c.back (l,t) 3 = c.angle t := by
  have s : c.move (c.back (l,t)) 3 = c.linear (c.back (l,t)) 3 :=
    c.reg.advance_gauss_s_of c.pole.near ((c.linear_n _).trans (h.axis_n t))
  rw [c.move_back,c.linear_s,canon,c.y_ang,show side false = 1 by rfl,one_mul] at s
  exact s.symm

theorem n (t) : c.bar l 0 t 2 = c.plane.ξ (c.angle t) := by
  have d := c.pitch_der (h.axis_n t) (c.bar l 0 t)
  rw [bar,c.post_zero,c.back_col,canon,
      Zone.y_u (a := (l,t)) false h.zone,h.axis_s,
      mul_neg, neg_inj,← div_eq_mul_inv] at d
  rw [bar,c.post_zero]
  exact (div_eq_one_iff_eq (c.planeξ _).pos.ne').mp d.symm

theorem spoke (t) : c.bar l 1 t = axis 0 := by
  have s := c.back_strip (l,t)
  apply s.inj
  have y := c.y_hol false (l,t)
  rw [bar,c.back_col,s.dirY,c.post_one,h.eq,
      canon,y.difZ_dir_add,y.difZ_dir_smul,y.difZ_dir_smul,
      Zone.y_z (a := (l,t)) false h.zone,Zone.y_t (a := (l,t)) false h.zone,
      show side false = 1 by rfl,one_smul,one_smul, c.eY, add_comm]

theorem u {t} (ht : |t| < 14) : c.bar l 0 t 1 = 0 := by
  have p : c.Port (l,t) := ⟨h.zone,ht⟩
  have d := p.quiet_pair false (c.post l 0) (0,1)
  rw [c.back_time,c.moving_vel (h.axis_n t), c.field_radial (h.axis_n t)] at d
  exact d.symm.trans (mul_eq_zero_of_right _ (p.radial false c.pilot 0))

theorem move_zero :
    c.move (c.back (l,0)) = c.d.start false l := by
  rw [c.move_back,canon,c.y_zero]

theorem bar_zero :
    difZ c.move (c.back (l,0)) (c.bar l 0 0) = c.d.u c.pitch := by
  rw [bar,c.post_zero,c.back_col]
  have d := (c.y_hol false (l,0)).hasDifZ_comp (f := fun l => (l,0))
    (.pair (HasDifZ.id (v := Pi.single 2 1)) (.const _))
  rw [funext (c.y_zero false)] at d
  exact d.difZ.symm.trans (h.zone.start_u.trans (congrArg c.d.u h.eq))

theorem pair_Y {v} (hv : v 1 = 0) :
    pair (c.b.g (c.d.hub c.pitch))
        (difZ c.move (c.back (l,0)) v) (c.b.dirY c.pitch) =
      c.plane.A c.hinge ^ 2 * v 0 := by
  have q := h.zone.hub_pair
  rw [h.eq] at q
  have s := c.back_strip (l,0)
  rw [← q, ← s.dirY,← h.move_zero,← s.pair_eq,
      c.field_gram (h.axis_n 0) hv (by rfl),h.axis_s]
  simp [angle,axis]

theorem unit_Y :
    pair (c.b.g (c.d.hub c.pitch)) (c.b.dirY c.pitch) (c.b.dirY c.pitch) =
      c.plane.A c.hinge ^ 2 := by
  simpa only [(c.back_strip (l,0)).dirY,show axis 0 0 = 1 by rfl,mul_one]
    using h.pair_Y (v := axis 0) rfl

theorem calibrated : c.bar l 0 0 0 = c.d.shiftMark := by
  let m := c.b.g (c.d.hub c.pitch)
  let u := c.d.u0 c.pitch
  let Y := c.b.dirY c.pitch
  let r := c.plane.A c.hinge ^ 2
  have hr := (c.planeA c.hinge).sq.pos.ne'
  have k : c.d.wheel = c.d.shiftMark - pair m u Y * r⁻¹ := rfl
  apply mul_left_cancel₀ hr
  rw [← h.pair_Y (h.u (t := 0) (by norm_num)), h.bar_zero]
  change pair m (u + c.d.wheel • Y) Y = r * _
  have j : pair m Y Y = r := h.unit_Y
  have f : pair m (u + c.d.wheel • Y) Y =
      pair m u Y + c.d.wheel * pair m Y Y := by
    unfold pair; rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [f,j,k,sub_mul,mul_assoc (pair m u Y),inv_mul_cancel₀ hr,mul_one]
  ring

theorem y_der (t) :
    HasDifZ (fun t => c.bar l 0 t 0) t 1 (difZ c.plane.W (c.angle t) 1) := by
  have r : HasDifZ (fun t => c.bar l 0 t 0) t 1
      (difZ c.vel (c.back (l,t)) (c.bar l 0 t) 0) :=
    (c.back_der (l,t) _).apply 0
  rwa [c.vel_der (h.axis_n t),h.axis_s,h.n,
      mul_div_cancel₀ _ (c.planeξ _).pos.ne'] at r

end Center

variable (c)

theorem W_hol (s) : HolAt c.plane.W s :=
  ⟨_,c.valid_plane.calculus.W_uniform.hol s⟩

def pend (s : K) := c.d.shiftMark + c.plane.W s - c.plane.W c.hinge

theorem pend_lifts : Lifts c.pend :=
  ((LiftsOn.const _).add c.valid_plane.calculus.W_uniform.lifts).sub (.const _)

theorem pend_zero : c.pend (c.angle 0) = c.d.shiftMark := by
  simp [pend,angle]

theorem pend_hol (s) : HolAt c.pend s :=
  ((HolAt.const _).add (c.W_hol s)).sub (.const _)

theorem pend_dif (s) : difZ c.pend s 1 = difZ c.plane.W s 1 := by
  have k := HolAt.const (x := s) c.d.shiftMark
  unfold pend
  rw [(k.add (c.W_hol s)).difZ_sub (.const _),k.difZ_add (c.W_hol s),
      difZ_const,difZ_const,sub_zero,zero_add]

theorem angle_der (t) : HasDifZ c.angle t 1 1 := by
  simpa only [zero_add,angle] using
    (HasDifZ.const c.hinge).add (.id (x := t) (v := (1 : K)))

theorem bar_lifts (i) {t} (ht : |t| < 14) :
    LiftsOn (c.bar l i) (uIcc 0 t) := by
  refine (c.back_reg.difZ_along (.const (c.post l i)) span_wide).lifts.comp
    ((LiftsOn.const l).pair .id) (fun v hv => ?_)
  change Price 0 v
  have d : |v| ≤ |(14 : K)| := by pairlift [ht,hv.1,hv.2]
  exact (Price.ofNat 14).of_abs_le d

/-- Frozen normalized kernel, as a function of absolute angle. -/
def heart (s : K) : Mat2 K :=
  let a := c.plane.A s
  let j := c.pend s
  let x := c.plane.ξ s
  !![x^2 + a^2 * j^2, a^2*j; a^2*j, a^2]

namespace Center
variable {c} (h : c.Center l)
include h

theorem y {t} (ht : |t| < 14) : c.bar l 0 t 0 = c.pend (c.angle t) := by
  have p : LiftsOn (fun t => c.bar l 0 t 0 - c.pend (c.angle t)) (uIcc 0 t) :=
    ((c.bar_lifts 0 ht).apply 0).sub
      (c.pend_lifts.comp ((LiftsOn.const c.hinge).add .id) (mapsTo_univ ..))
  have r := integralZ_eq_sub p (.const 0) (fun u _ => by
    have d := (h.y_der u).sub ((c.angle_der u).comp (c.pend_hol _))
    rwa [c.pend_dif,sub_self] at d)
  rw [integralZ_const_boxZ,smul_zero,h.calibrated,c.pend_zero,sub_self,sub_zero] at r
  exact sub_eq_zero.mp r.symm

theorem kernel (e) {t} (ht : |t| < 14) :
    c.kernel e c.g0 l t = c.heart (c.angle t) := by
  have p : c.Port (l,t) := ⟨h.zone,ht⟩
  have z (i) : c.bar l i t 1 = 0 := by
    fin_cases i
    · exact h.u ht
    · rw [show (⟨1,_⟩ : Fin 2) = 1 by rfl,h.spoke];rfl
  ext i j
  have g := p.entry e i j
  rw [c.field_gram (h.axis_n t) (z i) (z j),h.axis_s] at g
  refine g.trans ?_
  fin_cases i <;> fin_cases j <;>
    simp [heart,h.n,h.spoke,h.y ht,axis, pow_two, mul_assoc]

theorem recoil (e) {t} (ht : |t| < 14) :
    c.recoil e c.g0 l t = difZ c.heart (c.angle t) 1 := by
  refine difZ_congr_line ?_
  have f : LimZ (nhdsZ 0) (fun w : K => t + w • (1 : K)) t := by
    simpa using (LimZ.const t).add ((LimZ.id (x := (0 : K))).mul (.const 1))
  exact (Spine.pilot_abs_lt f ht).mono fun _ k =>
    (h.kernel e k).trans (congrArg _ (add_assoc ..).symm)

end Center

/-! ## Chirp settings -/

def tint : K := if c.m = .long then 1/5 else 0

theorem tint_ok : c.R.OK 0 c.tint := by
  unfold tint
  split
  · exact c.R.const _
  · exact c.R.const _

theorem chirp :
    c.tab.chirp c.m = !![c.tab.knob,0; c.tint,1] := by
  unfold tint
  cases c.m <;> rfl

def flute (l : Launch K) : Mat2 K :=
  !![c.tint,1; (c.ratio l)⁻¹ * c.tab.knob,0]

def tuning : Mat2 K :=
  !![c.tint,1; c.plane.ξ c.hinge,0]

variable {c}

theorem Center.flute (h : c.Center l) : c.flute l = c.tuning := by
  have k : c.tab.knob = c.b.ct c.pitch * c.plane.ξ c.hinge := rfl
  rw [Tower.flute,tuning,k,ratio,h.eq, inv_mul_cancel_left₀ c.pole.ct.pos.ne']

theorem lo (c : Tower) (e g F f l) (hf : Fringe.bias f = 0) :
    (c.spindle e g F f l).lo = !![0,c.ratio l;1,0] := by
  let o := c.spindle e g F f l
  have j : o.f.bias = 0 := hf
  have y : o.leafV = o.v := by rw [Shaft.leafV,j,Pi.zero_apply,smul_zero,sub_zero]
  change o.lo = _
  rw [Shaft.lo,y]
  rfl

theorem Zone.ratio (h : c.Zone l) : c.M.Box 2 (c.ratio l) := h.pitch.ct

theorem Zone.mix (h : c.Zone l) (e g F f) (hf : Fringe.bias f = 0) :
    (c.spindle e g F f l).lo⁻¹ * c.tab.chirp c.m = c.flute l := by
  let B := !![0,c.ratio l;1,0]
  have d : B.det ≠ 0 := by simpa [B] using h.ratio.pos.ne'
  have y : c.tab.chirp c.m = B * c.flute l := by
    rw [c.chirp]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B,flute,Matrix.mul_apply,Fin.sum_univ_two,
        mul_inv_cancel_left₀ h.ratio.pos.ne']
  rw [c.lo _ _ _ _ _ hf,y]
  change B⁻¹ * (B * _) = _
  rw [← mul_assoc,Matrix.nonsing_inv_mul _ d.isUnit,one_mul]

theorem Hop.flute {ε l'} (h : c.Hop ε l l') :
    c.M.Both ε 90 (c.flute l) (c.flute l') := by
  refine .matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact ((c.tint_ok.weaker (c.change 0)).refl h.nn).up
  · exact (c.M.one.refl h.nn).up
  · exact (h.ratio.inv h.lft.ratio h.rgt.ratio).mul (c.knob.ok.refl h.nn)
  · exact (c.M.ok_zero.refl h.nn).up

/-! ## Frozen comparison -/

abbrev mist (c : Tower) := c.tag 610

theorem mist_le (c : Tower) : c.mist ≤ c.tag 602 :=
  by ksolve (dial := c.dial) []

theorem mist_tiny (c : Tower) : c.mist ≤ c.tag 600.5 :=
  by ksolve (dial := c.dial) []

theorem Zone.freeze (h : c.Zone l) :
    ∃ l', c.Center l' ∧ c.M.O c.mist 20 (l-l') := by
  have x : c.M.O c.mist 0 (Fly.level c.h.ann l) := by
    refine c.M.unit_abs (h.le.trans ?_)
    unfold tip
    ksolve (dial := c.dial) []
  have y := (c.a.inv.ok.mul x).neg
  rw [Fly.level,Ann.x] at y
  change c.M.O c.mist 1 (-(c.b.a⁻¹ * (c.b.a * (-l 2 - c.pitch)))) at y
  rw [inv_mul_cancel_left₀ c.a.pos.ne',
      show -(-l 2 - c.pitch) = l 2 - -c.pitch by ring] at y
  refine ⟨Function.update l 2 (-c.pitch), by simp [Center], .pi fun i => ?_⟩
  rw [Pi.sub_apply]
  by_cases z : i = 2
  · rw [z, Function.update_self]
    exact y.up
  · rw [Function.update_of_ne z, sub_self]
    exact (c.M.mod_zero y.nn).up

/-- Inputs at a unit-time sample to all turning estimates:
normalized Gram, its rate, and chirp adjustment. -/
abbrev Feed := Mat2 K × Mat2 K × Mat2 K

def live (c : Tower) (e : Bool) (g : Background K) (a : Coord K) : Feed :=
  (c.kernel e g a.1 a.2, c.recoil e g a.1 a.2, c.flute a.1)

def ideal (c : Tower) (s : K) : Feed :=
  (c.heart s, difZ c.heart s 1, c.tuning)

theorem Center.live (h : c.Center l) (e) {t} (ht : |t| < 14) :
    c.live e c.g0 (l,t) = c.ideal (c.angle t) :=
  Prod.ext (h.kernel e ht) (Prod.ext (h.recoil e ht) h.flute)

variable {w : ℝ} {g : Background K}

theorem Loyal.live {ε a'} (h : c.Loyal ε g) (b : c.Cloud w g)
    (p : c.Split ε a a') (e) :
    c.M.Both ε 610 (c.live e g a) (c.live e c.g0 a') :=
  let j := h.kernel_jet e b p
  j.val.pair (j.der.pair p.hop.flute)

theorem Port.freeze (p : c.Port a) (b : c.Cloud w g) (e) :
    c.M.Both c.mist 610 (c.live e g a) (c.ideal (c.angle a.2)) := by
  obtain ⟨l,h,gap⟩ := p.zone.freeze
  rw [← h.live e p.time]
  have s : c.Split c.mist a (l,a.2) :=
    ⟨p,⟨h.zone,p.time⟩,c.mist_le,
      gap.pair (show c.M.O c.mist 0 (a.2-a.2) from
        by rw [sub_self]; exact c.M.mod_zero gap.nn)⟩
  exact (b.loyal (by ksolve (dial := c.dial) [])).live b s e

theorem Port.still_live (p : c.Port a) (b : c.Cloud w g) (s : Still c.h g a.1) (e) :
    c.live e g a = c.live e c.g0 a :=
  Prod.ext (p.still_kernel e b s)
    (Prod.ext (difZ_congr (p.still_germ_kernel e b s) _) rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Counter.Tower
