module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing.Gliders

/-!
# Flight

* Work directly in moving coordinates; the Gaussian gauge, jet
  identities and vacuum equation via lemmas in `Toolbox`. In
  particular the plane law.
* The shell, pocket chart and assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Front Quay

namespace Station

variable [Zoom] [Request] [Design] [Block] [Ridge] [Loop] (d : Station)
variable {p : K} {y z : V}

/-! ## Map to PP coordinates -/

/-- Moving chart to physical chart. -/
def χ := d.b.moveChart

/-- Moving chart to PP coordinates. -/
def lift (p) := d.F ∘ d.χ p

abbrev cabinAt (p) (y : V) := d.u.Small p (y 2)

lemma cp (h : d.cabinAt p y) : d.u.Range p := d.range_small h

lemma travel (h : d.cabinAt p y) : d.cabinAt p (d.b.moving p y) := by
  show d.u.Small p (d.b.moving p y 2)
  rw [d.moving_n (d.cp h)]
  exact h

lemma fly (h : d.cabinAt p y) : d.χ p y ∈ d.b.band := d.house.into (d.travel h)

lemma arrive (h : d.cabinAt p y) : d.χ p y ∈ d.u.band := d.band (d.fly h)

def probe (_ : Station) (p : K) (y : V) := vec3 p (y 2) (y 3)

lemma probe_ok (h : d.cabinAt p y) : d.probe p y ∈ d.u.strip := d.room_small h

def driftM (p) := columns (d.Y p) (d.r.U p) 0 (d.adv p)

lemma pose_χ (h : d.cabinAt p y) : d.pose (d.χ p y) = d.r.z p (y 2) (y 3) := by
  have e := d.house.position_g (z := d.b.moving p y) (d.travel h)
  rw [d.moving_n (d.cp h), d.moving_s (d.cp h)] at e
  exact e

lemma lift_bot (h : d.cabinAt p y) :
    bot2 (d.lift p y) = d.r.z p (y 2) (y 3) := (d.botF _).trans (d.pose_χ h)

lemma flyU (h : d.cabinAt p y) : bot2 (d.lift p y) ∈ d.U := by
  rw [d.lift_bot h]; exact d.ok.path _ (d.room_small h)

lemma lift_eq (h : d.cabinAt p y) :
    d.lift p y = d.driftM p *ᵥ y + d.position (d.probe p y) := by
  apply halves
  · rw [lift, Function.comp_apply, F, top2_stack2, χ, Spine.moveChart,
      d.house.fiber (z := d.b.moving p y) (d.travel h), d.moving_n (d.cp h), d.moving_s (d.cp h),
      d.moving_eq (d.cp h), motion]
    dsimp only
    rw [← Matrix.mulVec_mulVec, t_ex, Matrix.mulVec_add]
    rw [iv_vec d.A_ne, ← A, iv_vec d.A_ne]
    simp [columns_mul, driftM, step]
    rfl
  · rw [d.lift_bot h]
    simp [driftM, columns_mul, d.Y_bot, d.U_bot, d.bot_adv]
    rfl

/-- Explicit Jacobian of the lift. -/
def loom (p) (y) :=
  columns (d.Y p) (d.r.U p) (d.column 1 (d.probe p y))
    (d.adv p + d.column 2 (d.probe p y))

lemma det_loom (p y) : (d.loom p y).det = d.weight p * (d.H p (y 2) (y 3)).det := by
  rw [loom, det_up (d.Y_bot p) (d.U_bot p), b_add, d.bot_adv, zero_add]; rfl

lemma bot_loom (p y v) :
    bot2 (d.loom p y *ᵥ v) = d.H p (y 2) (y 3) *ᵥ bot2 v := by
  simp only [loom, columns_mul, H, cols_mul, b_add, b_smul, d.Y_bot, d.U_bot,
    d.bot_adv, smul_zero, zero_add]
  rfl

variable [ArcTheory]

lemma jac_lift (h : d.cabinAt p y) : jac (d.lift p) y = d.loom p y := by
  rw [jac_congr ((d.ev_cabin h).mono fun _ hz => d.lift_eq hz)]
  refine jac_eq_of_hasDifZ fun v => ?_
  have k : HasDifZ (d.probe p) y v (vec3 0 (v 2) (v 3)) :=
    diff_vec3 (.const _) (HasDifZ.id.apply 2) (HasDifZ.id.apply 3)
  refine correct ((diff_matrix (HasDifZ.id (x := y) (v := v)) (d.driftM p)).add
    (k.comp (d.pos_rate.atZ (d.probe_ok h)))) ?_
  rw [probe, d.transverse (d.room_small h), driftM, columns_mul, loom, columns_mul,
    smul_add, smul_zero]
  unfold probe
  abel

lemma hol_gauss (h : d.cabinAt p y) : HolAt (d.b.gauss p) y :=
  (d.house.gauss_ext.atZ (x := (p,y)) h).comp ((HolAt.const p).pair .id)

lemma hol_χ (h : d.cabinAt p y) : HolAt (d.χ p) y :=
  (d.hol_gauss (d.travel h)).comp (d.hol_moving (d.cp h) y)

lemma χ_motion (h : d.cabinAt p y) :
    jac (d.χ p) y = jac (d.b.gauss p) (d.b.moving p y) * d.motion p := by
  rw [← d.jac_moving (d.cp h) y]
  exact jac_comp (d.hol_gauss (d.travel h)) (d.hol_moving (d.cp h) _)

lemma loom_eq (h : d.cabinAt p y) :
    jac d.F (d.χ p y) * jac (d.χ p) y = d.loom p y :=
  (jac_comp (d.holF (d.arrive h)) (d.hol_χ h)).symm.trans (d.jac_lift h)

variable [GenericTheory]

omit [GenericTheory] in
lemma probe_airy (p y) : Airy (d.probe p) y :=
  .pi (v3 (.const p) ((Airy.id y).apply 2) ((Airy.id y).apply 3))

lemma loom_soft (h : d.cabinAt p y) : Soft (d.loom p) y :=
  let q := d.cp h
  let c (i) := (d.column_soft (d.probe_ok h) i).comp (d.probe_airy p y)
  .matrix fun i =>
    v4 (.const (lim_i (d.limY q) i)) (.const (lim_i (d.limU q) i))
      ((c 1).apply i) (((Soft.const (lim_stack (d.limMean q) .zero)).add (c 2)).apply i)

lemma loom_solid (h : d.cabinAt p y) : Solid (d.loom p y) := by
  have me := (d.goodH (d.room_small h) (y 3)).det
  have v := (d.loom_soft h).val
  refine ⟨v, ?_, lim_iv v ?_⟩
  · rw [d.det_loom]
    exact mul_ne_zero (d.weight_exact (d.cp h)).low.ne_zero
      (abs_pos.mp (lt_of_lt_of_le (by norm_num) me))
  · rw [d.det_loom, mul_inv]
    exact (d.weight_inv (d.cp h)).mul (lim_recip me)

/-! ## Moving metric -/

lemma routeχ (h : d.cabinAt p y) :
    Route (d.b.gMoving p) d.b.g (d.χ p) y where
  target := d.g_mesh (d.arrive h)
  hol := d.hol_χ h
  jacDet := right_ne_zero_of_mul (by
    rw [← Matrix.det_mul, d.loom_eq h]
    exact (d.loom_solid h).det)
  eqn := (d.ev_cabin h).mono fun _ k =>
    (pull_comp d.b.g (d.hol_gauss (d.travel k)) (d.hol_moving (d.cp h) _)).symm

lemma Glift (h : d.cabinAt p y) :
    d.b.gMoving p y = (d.loom p y)ᵀ * d.pp (d.lift p y) * d.loom p y := by
  rw [(d.routeχ h).eq, (d.g_route (d.arrive h)).eq, twice, d.loom_eq h]
  rfl

lemma route_lift (h : d.cabinAt p y) :
    Route (d.b.gMoving p) d.pp (d.lift p) y where
  target := d.pp_mesh (d.flyU h)
  hol := (d.holF (d.arrive h)).comp (d.hol_χ h)
  jacDet := by rw [d.jac_lift h]; exact (d.loom_solid h).det
  eqn := (d.ev_cabin h).mono fun y k => by
    change d.cabinAt p y at k
    rw [pull, d.jac_lift k, d.Glift k]

lemma G_mesh (h : d.cabinAt p y) : Mesh (d.b.gMoving p) y :=
  (d.routeχ h).source

lemma G_eq (h : d.cabinAt p y) :
    d.b.gMoving p y = (d.loom p y)ᵀ * d.μ (d.r.z p (y 2) (y 3)) * d.loom p y := by
  rw [d.Glift h, pp, d.lift_bot h]

lemma G_soft (h : d.cabinAt p y) : Soft (d.b.gMoving p) y := by
  have k := d.room_small h
  have pos := (d.pos_soft (d.probe_ok h)).comp (d.probe_airy p y)
  have rz : Soft (fun y => d.r.z p (y 2) (y 3)) y := .pi (v2 (pos.apply 2) (pos.apply 3))
  have m := (d.μ_soft (d.ok.path (y 3) k)).comp (f := fun y => d.r.z p (y 2) (y 3)) rz.toAiry
  have l := d.loom_soft h
  exact ((l.tr.mat_mul m).mat_mul l).congr
    ((d.ev_cabin h).mono fun y k => (d.G_eq (y := y) k).symm)

lemma G_solid (h : d.cabinAt p y) : Solid (d.b.gMoving p y) := by
  rw [d.Glift h]
  exact (d.μ_solid (d.flyU h)).conj (d.loom_solid h)

lemma mild (h : d.cabinAt p y) : d.b.Mild p y where
  two i j := ((d.G_soft h).entry i j).mild
  inverse := lim_e (d.G_solid h).inv
  det := by rw [d.Glift h]; exact neg_conj (d.μ_neg (d.flyU h)) (d.loom_solid h).det
  spatial := by
    rw [d.Glift h, pp, d.μ_eq, twice]
    refine (d.goodH (d.room_small h) (y 3)).spatial (d.e_close (d.flyU h)) ?_ ?_
    · rw [Matrix.det_mul]
      exact mul_ne_zero d.B4_ne (d.loom_solid h).det
    · intro v
      rw [← Matrix.mulVec_mulVec, b_ex, d.bot_loom]

lemma G_same (h : d.cabinAt p y) (n : z 2 = y 2) (s : z 3 = y 3) :
    d.b.gMoving p z = d.b.gMoving p y := by
  have k : d.cabinAt p z := by unfold cabinAt; rw [n]; exact h
  rw [d.G_eq k, d.G_eq h, loom, probe, n, s, loom, probe]

lemma G_slide (h : d.cabinAt p y) (a c) :
    d.b.gMoving p (slide a c y) = d.b.gMoving p y :=
  d.G_same h (add_zero _) (add_zero _)

lemma G_dy (h : d.cabinAt p y) : difZ (d.b.gMoving p) y (ev 0) = 0 :=
  diff_rail_zero (d.G_mesh h).hol fun _ => d.G_same h (by simp) (by simp)

lemma G_period (h : d.cabinAt p y) {α} (ha : Turn α) :
    d.b.gMoving p (y + Pi.single 3 α) = d.b.gMoving p y := by
  have n : (y + Pi.single 3 α : V) 2 = y 2 := by simp
  have s : (y + Pi.single 3 α : V) 3 = y 3 + α := by simp
  have k : d.cabinAt p (y + Pi.single 3 α) := by unfold cabinAt; rw [n]; exact h
  rw [d.G_eq k, d.G_eq h, loom, probe, n, s, d.z_loop (d.room_small h) ha,
    d.column_loop (d.room_small h) ha, d.column_loop (d.room_small h) ha, loom, probe]

/-! ## Normal geodesics -/

omit [ArcTheory] [GenericTheory] in
lemma lift_normal_data (h : d.cabinAt p y) : d.r.Normal d.μ p (y 2) :=
  d.ok.normal (d.room_small h)

omit [GenericTheory] in
lemma loom_n (h : d.cabinAt p y) :
    d.loom p y *ᵥ ev 2 = d.r.N p (y 2) (y 3) := by
  rw [loom, ev_column]
  exact (d.column_n (d.room_small h) (y 3)).difZ.symm.trans ((d.lift_normal_data h).path _)

def normalV (p) (y : V) := d.r.N p (y 2) (y 3)

omit [GenericTheory] in
lemma normalV_hol (h : d.cabinAt p y) : HolAt (d.normalV p) y :=
  holAt_pi_iff.mpr fun i =>
    ((d.follow.reg (.N i)).atZ (d.probe_ok h)).comp (d.probe_airy _ _).hol

omit [ArcTheory] [GenericTheory] in
lemma lift_con (h : d.cabinAt p y) :
    d.pp (d.lift p y) *ᵥ d.normalV p y = d.r.con p (y 2) (y 3) := by
  rw [normalV, pp, d.lift_bot h, (d.lift_normal_data h).vel]
  exact vec_iv (d.μ_neg (d.ok.path _ (d.room_small h))).ne _

lemma normal_geo (h : d.cabinAt p y) : connection (d.b.gMoving p) y (ev 2) = 0 := by
  have e : (fun y => jac (d.lift p) y *ᵥ ev 2) =ᶠ[nhdsZ y] d.normalV p :=
    (d.ev_cabin h).mono fun y k => by
      change d.cabinAt p y at k
      dsimp only
      rw [d.jac_lift k]
      exact d.loom_n k
  suffices difZ (fun _ => ev 2) y (ev 2) + connection (d.b.gMoving p) y (ev 2) = 0 by simpa
  apply (d.route_lift h).hamilton (.const _) (d.normalV_hol h) e
  calc
    _ = difZ (fun y => d.r.con p (y 2) (y 3)) y (ev 2) :=
      difZ_congr ((d.ev_cabin h).mono fun y k => d.lift_con (y := y) k) _
    _ = difZ (d.r.con p · (y 3)) (y 2) 1 :=
      difZ_congr_line (.of_forall (by simp [ev]))
    _ = _ := by
      rw [(d.lift_normal_data h).geo]
      ext i
      rw [d.pp_diff (d.flyU h), d.lift_bot h]
      rfl

/-! ## Initial surface -/

section

omit [GenericTheory]

lemma loom_angle (h : d.cabinAt p y) (n : y 2 = 0) :
    d.loom p y *ᵥ ev 3 = d.r.vel p (y 3) := by
  rw [loom, ev_column]
  change d.adv p + d.column 2 (d.probe p y) = _
  rw [probe, n, ← (d.column_s (d.room (d.cp h)) _).difZ, (d.orbit (d.cp h)).drift, adv,
    add_sub_cancel]

omit [ArcTheory] in
lemma loom_Y (p y) : d.loom p y *ᵥ ev 0 = d.Y p := by rw [loom, ev_column]; rfl

omit [ArcTheory] in
lemma loom_U (p y) : d.loom p y *ᵥ ev 1 = d.r.U p := by rw [loom, ev_column]; rfl

lemma con_foot (h : d.cabinAt p y) (n : y 2 = 0) :
    (d.loom p y)ᵀ *ᵥ d.r.con p 0 (y 3) = ev 2 := by
  have k := d.normal (d.cp h)
  have zero (v) (hv : bot2 v = 0) : d.r.con p 0 (y 3) ⬝ᵥ v = 0 := by
    rw [same_dot (k.foot _).1 (hv.trans b_zero.symm), dotProduct_zero]
  ext i
  rw [← pair_ev_left, pair, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  revert i
  apply v4
  · rw [d.loom_Y]; exact zero _ (d.Y_bot _)
  · rw [d.loom_U]; exact zero _ (d.U_bot _)
  · rw [d.loom_n h, n]; exact k.norm _
  · rw [d.loom_angle h n]; exact (k.foot _).2

end

lemma row_foot (h : d.cabinAt p y) (n : y 2 = 0) : d.b.gMoving p y 2 = ev 2 := by
  have c := d.lift_con h
  rw [normalV] at c
  have col : d.b.gMoving p y *ᵥ ev 2 = ev 2 := by
    rw [d.Glift h, ← Matrix.mulVec_mulVec, d.loom_n h, ← Matrix.mulVec_mulVec, c, n]
    exact d.con_foot h n
  ext i
  rw [← (d.G_mesh h).sym.apply, ← ev_col (d.b.gMoving p y), col]

lemma bending (h : d.cabinAt p y) (n : y 2 = 0) :
    -2 * Γ (d.b.gMoving p) y (ev 3) (ev 0) 2 = d.r.B p (y 3) := by
  have e := (d.route_lift h).mixed_const (ev 3) (ev 0) (z := d.Y p)
    ((d.ev_cabin h).mono fun y k => by
      change d.cabinAt p y at k
      rw [d.jac_lift k, d.loom_Y])
  rw [d.jac_lift h, d.loom_angle h n] at e
  have z := d.lift_bot h
  rw [n] at z
  rw [← d.ambient_bend z (d.cp h), ← e, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    d.con_foot h n]
  simp only [ev, single_dotProduct, one_mul]

/-! ## Velocity field -/

lemma vel_push (h : d.cabinAt p y) : jac (d.χ p) y *ᵥ d.b.vMoving p y = d.b.vel (d.χ p y) :=
  vec_iv (d.routeχ h).jacDet _

lemma vel_eq (h : d.cabinAt p y) :
    d.b.vMoving p y = (d.loom p y)⁻¹ *ᵥ d.rudder (d.χ p y) := by
  apply inj (d.loom_solid h).det
  rw [vec_iv (d.loom_solid h).det, ← d.loom_eq h, ← Matrix.mulVec_mulVec, d.vel_push h,
    d.push_vel (d.arrive h)]

lemma Y_push (h : d.cabinAt p y) : jac (d.χ p) y *ᵥ ev 0 = d.b.dirY p := by
  apply inj (d.g_route (d.arrive h)).jacDet
  rw [d.push_Y (d.arrive h) (d.cp h), Matrix.mulVec_mulVec, d.loom_eq h, d.loom_Y]

lemma U_push (h : d.cabinAt p y) : jac (d.χ p) y *ᵥ ev 1 = d.b.dirU p := by
  apply inj (d.g_route (d.arrive h)).jacDet
  rw [d.push_U (d.arrive h) (d.cp h), Matrix.mulVec_mulVec, d.loom_eq h, d.loom_U]

/-! ## Traveling on the stated strip -/

abbrev Flying (p : K) (y : V) := (p,y) ∈ d.b.gdom

section

omit [ArcTheory] [GenericTheory]

lemma near_range (h : d.b.Near p) : d.u.Range p := d.range (d.wide_by_near h)

lemma up (h : d.Flying p y) : d.cabinAt p y := d.cabin h

lemma base (h : d.b.Near p) (n : y 2 = 0) : d.Flying p y :=
  ⟨h, by show |y 2| < _; rw [n,abs_zero]; exact d.size_b.near.pos⟩

lemma travel_b (h : d.Flying p y) : d.Flying p (d.b.moving p y) := by
  refine ⟨h.1, ?_⟩
  show |d.b.moving p y 2| < _
  rw [d.moving_n (d.near_range h.1)]
  exact h.2

lemma start (h : d.b.Near p) (n : y 2 = 0) :
    d.χ p y 2 = p ∧ d.χ p y 3 = y 3 := by
  have k := d.travel_b (d.base h n)
  have e := d.moving_n (d.near_range h) y
  unfold χ Spine.moveChart
  constructor
  · simpa [e,n,sub_eq_zero] using d.runway.gauss_n k
  · simpa [e,n,d.moving_s (d.near_range h), sub_eq_zero] using d.runway.gauss_s k

end

omit [GenericTheory] in
lemma normal_χ (h : d.b.Near p) (n : y 2 = 0) :
    jac (d.χ p) y 2 2 = -(d.r.ξ p (y 3))⁻¹ := by
  have k := d.up (d.base h n)
  have a := d.normal_push (d.arrive k) (jac (d.χ p) y *ᵥ ev 2)
  obtain ⟨e,f⟩ := d.start h n
  rw [Matrix.mulVec_mulVec, d.loom_eq k, e, f, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, d.con_foot k n, ev_col,
    show ev 2 = Pi.single 2 1 from rfl, single_dotProduct, Pi.single_eq_same] at a
  apply mul_left_cancel₀ (d.xi_pos (d.near_range h) (y 3)).ne'
  rw [mul_neg, mul_inv_cancel₀ (d.xi_pos (d.near_range h) (y 3)).ne']
  linear_combination a

lemma velocity_foot (h : d.b.Near p) (n : y 2 = 0) : d.b.vMoving p y = ev 3 := by
  have k := d.up (d.base h n)
  obtain ⟨e,f⟩ := d.start h n
  rw [d.vel_eq k, rudder, e, f, ← d.loom_angle k n, iv_vec (d.loom_solid k).det]

/-! ## Comparison with Gaussian metric -/

def land (p) (z) := (d.motion p)⁻¹ *ᵥ z

section

omit [GenericTheory]

omit [ArcTheory] in
lemma land_n (h : d.u.Range p) (z) : d.land p z 2 = z 2 := congrFun (d.back_motion h z) 0
omit [ArcTheory] in
lemma land_s (h : d.u.Range p) (z) : d.land p z 3 = z 3 := congrFun (d.back_motion h z) 1

omit [ArcTheory] in
lemma land_ok (h : d.u.Range p) (z) : d.b.moving p (d.land p z) = z := by
  rw [d.moving_eq h]
  exact vec_iv (d.low_motion h).ne_zero _

lemma jac_land (h : d.cabinAt p z) :
    jac (d.χ p) (d.land p z) = jac (d.b.gauss p) z * d.motion p := by
  rw [d.χ_motion, d.land_ok (d.cp h)]
  unfold cabinAt
  rw [d.land_n (d.cp h)]
  exact h

end

omit [GenericTheory] in
lemma gauss_n (h : d.b.Near p) (n : z 2 = 0) :
    jac (d.b.gauss p) z 2 2 = -(d.b.ξ p (z 3))⁻¹ := by
  have k := d.up (d.base h n)
  have a := d.normal_χ h ((d.land_n (d.cp k) z).trans n)
  rw [d.jac_land k, d.land_s (d.cp k), ← ev_col (_ * _), ← Matrix.mulVec_mulVec,
    d.motion_n, ev_col] at a
  have e : d.b.ξ p = d.r.ξ p := congrArg J.Plane.ξ (d.plane (d.cp k))
  rw [a,e]

lemma gauss_v (h : d.b.Near p) (n : z 2 = 0) :
    jac (d.b.gauss p) z *ᵥ d.b.drift p = d.b.vel (d.b.gauss p z) := by
  have k := d.up (d.base h n)
  have y := (d.land_n (d.cp k) z).trans n
  have a := d.vel_push (d.up (d.base h y))
  rw [d.jac_land k, d.velocity_foot h y, ← Matrix.mulVec_mulVec, d.motion_s (d.cp k), χ,
    Spine.moveChart, d.land_ok (d.cp k)] at a
  exact a

lemma gauss_G (h : d.cabinAt p z) :
    d.b.gGauss p z = (d.motion p)⁻¹ᵀ * d.b.gMoving p z * (d.motion p)⁻¹ := by
  have k := d.cp h
  rw [← d.G_same h (d.land_n k z) (d.land_s k z), Spine.gMoving, pull,
    d.jac_moving k, d.land_ok k, twice_iv _ (d.low_motion k).ne_zero]

lemma gauss_G_inv (h : d.cabinAt p z) :
    (d.b.gGauss p z)⁻¹ = d.motion p * (d.b.gMoving p z)⁻¹ * (d.motion p)ᵀ := by
  rw [d.gauss_G h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.nonsing_inv_nonsing_inv _ (d.low_motion (d.cp h)).ne_zero.isUnit, mul_assoc]

/-! ## Changing the moving fiber inputs

For velocity cost in particular we need formulas free of growth in
unbounded coordinates even on discs around the strip, where we
haven't assumed strict fiber equivariance of the Gaussian map. But
pose equality still allows us to read the glider velocity: the
ambiguity in angle just has a whole turn. -/

section

omit [ArcTheory] [GenericTheory]

lemma rudder_pose {x} (hx : x ∈ d.b.band) (hy : y ∈ d.b.band) (e : d.pose x = d.pose y) :
    d.rudder x = d.rudder y := by
  let z := stack2 (top2 x) (bot2 y)
  have hz : z ∈ d.b.band := hy
  have c : d.b.chart x = d.b.chart z := by
    rw [d.house.chart (d.band hx), d.house.chart (d.band hz)]
    exact congrArg _ e
  have k := (d.card.chart_eq hx hz).mp c
  have p : x 2 = y 2 := sub_eq_zero.mp k.2.2.1
  have t : Turn (x 3 - y 3) := k.2.2.2
  rw [rudder, p, ← add_sub_cancel (y 3) (x 3), d.vel_loop (d.room (d.band hy)) t, rudder]

lemma rudder_χ (h : d.cabinAt p y) :
    d.rudder (d.χ p y) = d.rudder (d.b.gauss p y) :=
  d.rudder_pose (d.fly h) (d.house.into (z := y) h)
    ((d.pose_χ h).trans (d.house.position_g (z := y) h).symm)

end

/-! ## Cost of moving metrics and velocities -/

section
open Function (uncurry)

section

omit [GenericTheory]

omit [ArcTheory] in
lemma probe_shift : ShiftRate 0 d.u.cabin (uncurry d.probe) :=
  let s : ShiftRate 0 d.u.cabin (fun x => x) := .id le_rfl
  shift_vec3 s.fst (s.snd.apply 2) (s.snd.apply 3)

lemma path_rate :
    Rate d.w d.u.cabin (fun x => d.r.z x.1 (x.2 2) (x.2 3)) :=
  rate_bot ((d.pos_rate.comp_shift d.probe_shift (fun _ h => d.room_small h)
    le_rfl d.hw).mono (zero_add _).le)

lemma here {B S : Type} [Prices B] [Arcs B] [Reps B S] {f : K → B} {w}
    (h : Rate w d.scope f) (hw : 0 ≤ w) : Rate w d.u.cabin (fun x => f x.1) :=
  (h.comp_shift (ShiftRate.id le_rfl).fst (fun _ k => d.range_small k)
    le_rfl hw).mono (zero_add _).le

variable [TransferTheory] [FilterTheory]

lemma loom_rate : Rate (2*d.w) d.u.cabin (uncurry d.loom) := by
  have s (i) := ((d.column_rate i).comp_shift d.probe_shift (fun _ h => d.core_cabin h _)
    le_rfl d.two_nonneg).mono (zero_add _).le
  exact rate_columns (d.here d.Y_rate d.two_nonneg) (d.here d.U_rate d.two_nonneg)
    (s 1) ((d.here d.adv_rate d.two_nonneg).add (s 2))

end

omit [ArcTheory] [GenericTheory] in
lemma narrow {B S : Type} [Prices B] [Arcs B] [Reps B S] {f g : K × V → B} {w}
    (h : Rate w d.u.cabin f) (hw : 0 ≤ w)
    (e : ∀ p y, d.cabinAt p y → g (p,y) = f (p,y)) :
    Rate w d.b.gdom g :=
  (h.restrict (fun _ k => d.cabin k)).congr fun _ k z hz =>
    (e z.1 z.2 (d.cabin_disc k (disc_anti hw hz))).symm

variable [TransferTheory] [FilterTheory]

lemma G_rate : Rate (7*d.w) d.b.gdom (uncurry d.b.gMoving) := by
  have hw := d.hw
  have l := d.loom_rate
  have m := d.μ_rate.comp d.path_rate (fun _ h => d.ok.path _ (d.room_small h)) hw hw
  have g := (l.transpose.matMul m (by positivity) (by positivity)).matMul l
    (by positivity) (by positivity)
  exact (d.narrow (g := uncurry d.b.gMoving) g (by positivity) (fun _ _ h => d.G_eq h)).mono
    (le_of_eq (by ring))

lemma v_rate : Rate (cost d.w) d.b.gdom (uncurry d.b.vMoving) := by
  have hw := d.hw
  have j := d.loom_rate.matrix_inv (fun x h => (d.loom_solid (y := x.2) h).low)
    d.two_nonneg le_rfl
  have v := d.rudder_rate.comp_shift d.house.gauss_ext (fun _ h => d.band (d.house.into h)) hw hw
  have r := j.mulVec v (by positivity) (by positivity)
  refine (d.narrow r (by positivity) ?_).mono ?_
  · intro p y h
    rw [Function.uncurry_apply_pair, d.vel_eq h, d.rudder_χ h]; rfl
  · rw [Fintype.card_fin, Nat.cast_ofNat, cost]; linarith

lemma gaussG_rate : Rate (cost d.w) d.b.gdom (uncurry d.b.gGauss) := by
  have hw := d.hw
  have T := (d.here d.motion_inv_rate (by positivity)).restrict (U' := d.b.gdom)
    (fun _ k => d.cabin k)
  have r := (T.transpose.matMul d.G_rate (by positivity) (by positivity)).matMul T
    (by positivity) (by positivity)
  exact (r.congr (fun _ h z k =>
    (d.gauss_G (z := z.2) (d.cabin_disc h (disc_anti (by positivity) k))).symm)).mono
      (by unfold cost; linarith)

lemma gaussG_inv_rate : Rate (cost d.w) d.b.gdom (fun x => (d.b.gGauss x.1 x.2)⁻¹) := by
  have hw := d.hw
  have T := (d.here d.motion_rate (by positivity)).restrict (U' := d.b.gdom)
    (fun _ k => d.cabin k)
  have I := d.G_rate.matrix_inv (fun x k => (d.G_solid (d.up k)).low) (by positivity) le_rfl
  have r := (T.matMul I (by positivity) (by positivity)).matMul T.transpose
    (by positivity) (by positivity)
  exact (r.congr (fun _ h z k =>
    (d.gauss_G_inv (z := z.2) (d.cabin_disc h (disc_anti (by positivity) k))).symm)).mono
      (by rw [Fintype.card_fin, Nat.cast_ofNat, cost]; linarith)

end

/-! ## Gaussian gauge -/

variable [TransferTheory] [FilterTheory] [IntegrationTheory]

omit [IntegrationTheory] in
lemma hol_v (h : d.Flying p y) : HolAt (d.b.vMoving p) y :=
  (d.v_rate.atZ h).comp ((HolAt.const p).pair .id)

lemma normal_strip (h : d.Flying p y) : NormalAt (d.b.gMoving p) y :=
  normal_gauge (r := d.b.near) (d.G_rate.slice p (fun _ k => ⟨h.1,k⟩)).lifts
    (fun _ k => d.G_mesh (d.up ⟨h.1,k⟩))
    (fun _ k => d.normal_geo (d.up ⟨h.1,k⟩))
    (fun _ n => d.row_foot (d.up (d.base h.1 n)) n)
    y h.2

lemma gauss_row (h : d.Flying p z) : d.b.gGauss p z 2 = ev 2 := by
  have k := d.up h
  have i : (d.motion p)⁻¹ *ᵥ ev 2 = ev 2 := by
    nth_rw 1 [← d.motion_n p]
    exact iv_vec (d.low_motion (d.cp k)).ne_zero _
  ext j
  rw [← ev_col (d.b.gGauss p z), ← pair_ev_left, d.gauss_G k, pair_conj, i,
    (d.normal_strip h).evaluate, ← land, d.land_n (d.cp k)]
  simp [ev, Pi.single_apply, eq_comm]

lemma gaussian : d.b.Gaussian (cost d.w) where
  into := d.runway.into
  ungauss_gauss := d.runway.ungauss_gauss
  gauss_ungauss := d.runway.gauss_ungauss
  gauss_slide := d.runway.gauss_slide
  gauss_flip := d.runway.gauss_flip
  gauss_deck := d.runway.gauss_deck
  gauss_n := d.runway.gauss_n
  ungauss_n := d.runway.ungauss_n
  gauss_s := d.runway.gauss_s
  gauss_ξ h := d.gauss_n h.1
  drift_tangent h := d.gauss_v h.1
  gauss_reg := d.runway.gauss_reg.mono d.tend
  ungauss_reg := d.runway.ungauss_reg.mono d.tend
  gauss_shift h := (d.runway.gauss_shift h).mono (neg_le_neg d.tend)
  ungauss_shift h := (d.runway.ungauss_shift h).mono (neg_le_neg d.tend)
  gauss_det := d.runway.gauss_det
  gGauss_row := d.gauss_row
  gGauss_reg := d.gaussG_rate
  gGauss_inv_reg := d.gaussG_inv_rate

lemma regular : d.b.Regular (cost d.w) :=
  ⟨d.size_b.mono d.tend, d.card.mono d.tend, d.metric, d.gliders, d.gaussian⟩

/-! ## Along-axis conditions -/

/-- Pitch drop from base. -/
def dropP (p) (y) := p - d.χ p y 2
def ratio (p) (y) := d.b.ℓ (d.χ p y 2) / d.b.ℓ p

section

omit [TransferTheory] [FilterTheory] [IntegrationTheory]

omit [GenericTheory] in
lemma ratio_hol (h : d.cabinAt p y) : HolAt (d.ratio p) y := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact ((d.ell_rate.atZ (d.fly h)).comp (f := fun y => d.χ p y 2) ((d.hol_χ h).apply 2)).mul (.const _)

omit [GenericTheory] in
lemma drop_diff (h : d.cabinAt p y) (v) :
    difZ (d.dropP p) y v = -(jac (d.χ p) y *ᵥ v) 2 := by
  unfold dropP
  rw [(HolAt.const _).difZ_sub ((d.hol_χ h).apply 2), (d.hol_χ h).difZ_apply,
    jac_mulVec (d.hol_χ h), difZ_const, zero_sub]

lemma ratio_mom (h : d.cabinAt p y) :
    pair (d.b.gMoving p y) (ev 0) (d.b.vMoving p y) = d.ratio p y * d.dropP p y := by
  rw [(d.routeχ h).pairing, d.Y_push h, d.vel_push h, d.Y_charge (d.arrive h) (d.cp h),
    neg_mul, ← mul_neg, neg_sub, dropP, ratio]

lemma yy (h : d.b.Near p) (n : y 2 = 0) : d.b.gMoving p y 0 0 = d.r.A p (y 3) ^ 2 := by
  have k := d.up (d.base h n)
  have e := d.length_Y (d.arrive k)
  rw [(d.start h n).1, (d.start h n).2] at e
  rw [← ev_col (d.b.gMoving p y), ← pair_ev_left, (d.routeχ k).pairing, d.Y_push k, e]

lemma us (h : d.b.Near p) (n : y 2 = 0) : d.b.gMoving p y 1 3 = 1 := by
  have k := d.up (d.base h n)
  have e := (d.charges (d.arrive k)).2
  rw [(d.start h n).1] at e
  rw [← ev_col (d.b.gMoving p y), ← pair_ev_left, ← d.velocity_foot h n,
    pair_swap (d.G_mesh k).sym, (d.routeχ k).pairing, d.U_push k, d.vel_push k, e]

end

lemma bend_axis (h : d.b.Near p) (n : y 2 = 0) :
    difZ (d.b.gMoving p) y (ev 2) 0 3 = d.r.B p (y 3) := by
  have k := d.normal_strip (d.base h n)
  rw [← d.bending (d.up (d.base h n)) n, k.toMesh.swap, k.bend, pair_ev_left, ev_col]

omit [IntegrationTheory] in
lemma moving_geo (h : d.Flying p y) :
    difZ (d.b.vMoving p) y (d.b.vMoving p y) + connection (d.b.gMoving p) y (d.b.vMoving p y) = 0 :=
  let k := d.up h
  (d.routeχ k).geodesic_field (d.hol_v h)
    ((d.ev_cabin k).mono fun _ k' => d.vel_push k')
    (d.vel_hol (d.arrive k)) (d.geodesic (d.arrive k))

lemma at_helm (h : d.b.Near p) :
    Axis.Helm (d.b.gMoving p) (d.b.vMoving p) d.b.near (d.r.plane p) (d.dropP p) (d.ratio p) := by
  have r := d.near_range h
  have fly {y} (k : y ∈ spanN d.b.near) : d.Flying p y := ⟨h,k⟩
  have cab {y} (k : y ∈ spanN d.b.near) := d.up (fly k)
  exact {
    pos := d.size_b.near.pos
    normal k := d.normal_strip (fly k)
    dy k := d.G_dy (cab k)
    hol k := d.hol_v (fly k)
    null k := by rw [(d.routeχ (cab k)).pairing, d.vel_push (cab k), d.null (d.arrive (cab k))]
    geo k := d.moving_geo (fly k)
    R_hol k := (HolAt.const _).sub ((d.hol_χ (cab k)).apply _)
    E_hol k := d.ratio_hol (cab k)
    pitch k := by rw [d.drop_diff (cab k), d.vel_push (cab k), d.vel_2 (d.arrive (cab k)), neg_zero]
    mom k := d.ratio_mom (cab k)
    vel := d.velocity_foot h
    yy := d.yy h
    us := d.us h
    foot n := by rw [dropP, (d.start h n).1, sub_self]
    factor n := by
      rw [ratio, (d.start h n).1, d.couple.ℓ (d.room r), div_self (d.ell_ne r)]
    normal_pitch n := by
      rw [d.drop_diff (d.up (d.base h n)), ev_col, d.normal_χ h n, neg_neg]; rfl
    bend := d.bend_axis h
    A_hol := d.A_hol r
    ξ_hol := d.xi_hol r
    A_ne s := (d.A_pos r s).ne'
    ξ_ne s := (d.xi_pos r s).ne'
    W_diff := d.W_diff r
    center := (d.profile r).center }

lemma at_helm' (h : d.b.Near p) :
    Axis.Helm (d.b.gMoving p) (d.b.vMoving p) d.b.near (d.b.plane p) (d.dropP p) (d.ratio p) := by
  rw [d.plane (d.near_range h)]
  exact d.at_helm h

lemma plane_law [Cal.ZoomTheory] [EE.Theory] {lam} (vac : d.b.Vacuum lam) (quiet : d.b.Quiet p) :
    Law (d.b.plane p) (cost d.w) := by
  have h := d.near_by_quiet quiet
  have helm := d.at_helm h
  apply d.law (d.near_range h)
  intro s
  let y := vec4 0 0 0 s
  have n : y 2 = 0 := rfl
  have k := d.up (d.base h n)
  have q := d.fly k
  have v := vac (d.b.chart (d.χ p y)) (by rw [d.card.pitch_chart q, (d.start h n).1]; exact quiet)
  exact helm.crown.vacuum n (helm.contact n) ((d.routeχ k).ricci_eq (d.vacuum_g q v))

lemma flown (planes : ∀ p, d.b.Quiet p → (d.b.plane p).Valid (cost d.w)) :
    d.b.Flown (cost d.w) where
  planes := planes _
  flights h := d.flight (d.wide_by_near h)
  phi h := d.phi (d.near_range (d.near_by_quiet h))
  omega h := d.omega (d.near_range (d.near_by_quiet h))
  metric := d.G_rate.mono (by unfold cost; linarith only [d.hw])
  velocity := d.v_rate
  mild h := d.mild (d.up h)
  axis h := (d.at_helm' h).axis
  along h := (d.at_helm' (d.near_by_quiet h)).along
  symm h := (d.normal_strip h).sym
  row h := (d.normal_strip h).row
  toric h := d.G_slide (d.up h)
  periodic h := d.G_period (d.up h)

end Station
end

/-!
# More wing geometry

* The shell chart (unit fiber coordinates). Transfer glider
  identities, vacuum and circularity for use by the spin argument.
* Gentle ambient metric, bending test and convexity.
* Marked annulus and pocket chart.
* Assembly of `Wing.Theory`.
-/

section

open ZoomCalc Filter Set
open scoped Topology

open ZoomCalc.Cart ZoomCalc.BigZ Jacobian
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Swift

open Front Ell.Orbit
open EE.Spot (ricci)

variable [Request] [Design] [Block] [Ridge] [Loop]

namespace Station

variable [Zoom] (d : Station)

/-! ## Shell metric -/

abbrev σ := Shell.metric d.a d.b d.r
abbrev gust := Shell.k d.a d.b d.r
abbrev yaw := Shell.y d.a d.b d.r

variable {q : V}

/-- Restore physical fiber coordinates. -/
def rollUp (q : V) := ex d.L *ᵥ q

lemma roll_p (q) : d.rollUp q 2 = q 2 := p_ex ..
lemma roll_s (q) : d.rollUp q 3 = q 3 := s_ex ..

lemma roll_band (h : q ∈ d.u.band) : d.rollUp q ∈ d.u.band := by
  show d.u.Range _
  rw [d.roll_p]
  exact h

lemma roll_b (h : q ∈ d.b.band) : d.rollUp q ∈ d.b.band := by
  show d.b.Wide _
  rw [d.roll_p]
  exact h

lemma roll_hol (q) : HolAt d.rollUp q := hol_matrix .id _
lemma jacRoll (q) : jac d.rollUp q = ex d.L := jac_mulVec_const ..

lemma L4_ne : (ex d.L).det ≠ 0 := by rw [det_ex]; exact d.L_ne

lemma roll_gust (h : q ∈ d.u.band) :
    ex d.L *ᵥ d.gust q = d.b.vel (d.rollUp q) := by
  have : d.gust q = stack2 (d.B *ᵥ top2 (d.rudder q)) (vec2 0 1) := rfl
  rw [this, ex, diag2_mulVec, top2_stack2, bot2_stack2,
    Matrix.one_mulVec, Matrix.mulVec_mulVec, d.feed, ← d.vel h, Spine.vel,
    Spine.vel, d.roll_p, d.roll_s]

lemma roll_yaw (h : q ∈ d.u.band) :
    ex d.L *ᵥ d.yaw (q 2) = d.b.dirY (d.rollUp q 2) := by
  change _ *ᵥ ex d.B *ᵥ d.Y (q 2) = _
  rw [Matrix.mulVec_mulVec, ex_mul, d.feed, d.roll_p, d.dirY h]

section

variable [ArcTheory]

lemma σ_eq (h : q ∈ d.u.band) :
    d.σ q = (d.S q)ᵀ * d.e (d.pose q) * d.S q := by
  rw [S, ← d.D_dz (d.room h)]
  rfl

lemma σ_g (h : q ∈ d.u.band) :
    d.σ q = (ex d.L)ᵀ * d.b.g q * ex d.L := by
  rw [d.σ_eq h, d.g_eq h, twice, d.μ_eq, twice, d.jacF_unit h]

lemma σ_roll (h : q ∈ d.u.band) :
    d.σ q = (ex d.L)ᵀ * d.b.g (d.rollUp q) * ex d.L := by
  rw [d.σ_g h, d.g_same h (d.roll_p _) (d.roll_s _)]

lemma σ_rate [TransferTheory] [FilterTheory] : Rate (11*d.w) d.b.band d.σ := by
  have hw := d.hw
  have L : Rate d.w d.b.band (fun _ => ex d.L) := .const (price_ex d.price_L hw)
  exact (((L.transpose.matMul d.g_rate hw (by positivity)).matMul L (by positivity) hw).mono
    (show _ ≤ 11*d.w by linarith)).congr fun _ h _ k =>
      (d.σ_g (d.band_disc h (disc_anti (by positivity) k))).symm

lemma σ_period (h : q ∈ d.u.band) :
    d.σ (q + Pi.single 3 (2*K.pi)) = d.σ q := by
  let v : V := Pi.single 3 (2*K.pi)
  have deck : Deck v := by
    have a := mul_ne_zero two_ne_zero K.pi_pos.ne'
    change _ ∧ Turn 0 ∧ _ ∧ Turn (2*K.pi)
    simp only [Turn, div_self a, zero_div]
    exact ⟨rfl,.zero,rfl,.one⟩
  have k : q+v ∈ d.u.band := by
    show d.u.Range _
    rw [Pi.add_apply, deck.2.2.1, add_zero]
    exact h
  rw [d.σ_g k, d.σ_g h, d.g_deck h deck]

variable [GenericTheory]

lemma σ_almost (h : q ∈ d.u.band) : Almost (d.σ q) := by
  rw [d.σ_eq h]
  exact (d.goodD (d.room h) _).almost (d.e_close (d.poseU h))

lemma σ_route (h : q ∈ d.u.band) : Route d.σ d.b.g d.rollUp q where
  hol := d.roll_hol q
  target := d.g_mesh (d.roll_band h)
  jacDet := by rw [d.jacRoll]; exact d.L4_ne
  eqn := (d.ev_band h).mono fun _ k => by rw [pull, d.jacRoll, d.σ_roll k]

lemma σ_mesh (h : q ∈ d.u.band) : Mesh d.σ q := (d.σ_route h).source

lemma σ_lapse [Cal.ZoomTheory] (h : q ∈ d.u.band) :
    lapse (d.σ q) = d.r.ξ (q 2) (q 3) := by
  refine (d.σ_almost h).lapse_eq (d.σ_mesh h).sym (d.xi_pos h _) ?_
  rw [d.σ_g h, inv_ex d.L_ne, d.aperture h]

lemma σ_placed (h : q ∈ d.u.band) : Placed d.σ q where
  toIsMetricAt := (d.σ_mesh h).spot
  gram_neg := (d.σ_almost h).gram_neg
  base_pos := (d.σ_almost h).base_pos (d.σ_mesh h).sym
  ss := (d.σ_almost h).ss (d.σ_mesh h).sym
  stationary := (d.ev_band h).mono fun _ k i => by
    rw [(d.σ_mesh k).dm]
    apply diff_rail_zero (d.σ_mesh k).hol
    intro t
    rw [σ, Shell.metric, rail_other, rail_other]
    · rfl
    all_goals fin_cases i <;> decide

lemma curvature_σ (h : q ∈ d.u.band) (u v) :
    Shell.curvature d.σ q u v =
      Γ d.b.g (d.rollUp q) (ex d.L *ᵥ u) (ex d.L *ᵥ v) 2 := by
  have e := (d.σ_route h).mixed_const u v
    (z := ex d.L *ᵥ v) (.of_forall fun _ => by rw [d.jacRoll])
  rw [d.jacRoll] at e
  rw [← e, p_ex]
  rfl

end

/-! ## The shell chart -/

/-- To Cartesian. -/
def X := d.b.chart ∘ d.rollUp

lemma into_X (h : q ∈ d.b.band) : d.X q ∈ d.b.tube :=
  d.chart_tube (d.roll_b h)

section

variable [ArcTheory]

lemma X_hol (h : q ∈ d.b.band) : HolAt d.X q :=
  (d.card.chart_reg.atZ (d.roll_b h)).comp (d.roll_hol q)

lemma jacX (h : q ∈ d.b.band) :
    jac d.X q = jac d.b.chart (d.rollUp q) * ex d.L := by
  rw [X, jac_comp (d.card.chart_reg.atZ (d.roll_b h)) (d.roll_hol q), d.jacRoll]

lemma jacX_det (h : q ∈ d.b.band) : (jac d.X q).det ≠ 0 := by
  rw [d.jacX h, Matrix.det_mul]
  exact mul_ne_zero (d.card.chart_det (d.roll_b h)) d.L4_ne

lemma X_eq (h : q ∈ d.b.band) :
    d.σ q = (d.b.len ^ 2)⁻¹ • ((jac d.X q)ᵀ * d.b.gCart (d.X q) * jac d.X q) := by
  rw [d.σ_roll (d.band h), Spine.g, pull, Matrix.mul_smul, smul_mul_assoc, twice, d.jacX h]
  rfl

def winglet (q) := d.a.frame (q 0) (q 1) (d.pose q)

lemma jacX_unit (h : q ∈ d.b.band) :
    jac d.X q = d.b.len • (d.winglet (d.rollUp q) * d.S (d.rollUp q)) :=
  (d.jacX h).trans (d.jac_unit (d.band (d.roll_b h)))

omit [ArcTheory] in
lemma flat_column (q) (i) {j} (b : bot2 (ev j) = 0) :
    (d.winglet q * d.S q) i j = d.winglet q i j := by
  have e : d.S q *ᵥ ev j = ev j :=
    halves (by rw [S,t_diag, Matrix.one_mulVec]) (by rw [S,b_diag,b,Matrix.mulVec_zero])
  rw [← ev_col (_ * _), ← Matrix.mulVec_mulVec, e, ev_col]

lemma jacX_zero (h : q ∈ d.b.band) (i) :
    jac d.X q i 0 = d.b.len * d.b.red * AxK.dt i := by
  rw [d.jacX_unit h, Matrix.smul_apply, d.flat_column _ _ b_0,
    winglet, d.belt.frame_zero, d.red, mul_assoc]
  rfl

lemma jacX_one (h : q ∈ d.b.band) (i) :
    jac d.X q i 1 = d.b.len / 3 * AxK.axis (d.X q) i := by
  rw [d.jacX_unit h, Matrix.smul_apply, d.flat_column _ _ b_1, winglet, d.belt.frame_one,
    X, Function.comp_apply, d.house.chart (d.band (d.roll_b h)), smul_eq_mul, pose]
  ring

omit [ArcTheory] in
lemma mer_column (q) (i j) :
    (d.winglet q * d.S q) i (bas j) =
      d.winglet q i 2 * d.D (q 2) (q 3) 0 j +
        d.winglet q i 3 * d.D (q 2) (q 3) 1 j := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, bas, S, diag2, stack2]

lemma winglet_bound [GenericTheory] (h : q ∈ d.u.band) (i j) :
    |(d.winglet q * d.S q) i j| ≤ 2 := by
  have m := d.roomU (d.poseU h)
  have b (k) : |d.winglet q i k| ≤ 2 :=
    size_matrixK_le_iff.mp (d.belt.frame_bound _ _ m) _ _
  have c (k) : |(d.winglet q * d.S q) i (bas k)| ≤ 2 := by
    obtain ⟨u,v⟩ := d.belt.frame_mer (q 0) (q 1) m i
    rw [d.mer_column]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_right u (abs_nonneg _))
      (mul_le_mul_of_nonneg_right v (abs_nonneg _))).trans ((d.goodD (d.room h) _).column k)
  apply v4 _ _ (c 0) (c 1) j
  · rw [d.flat_column _ _ b_0]; exact b 0
  · rw [d.flat_column _ _ b_1]; exact b 1

lemma jacX_bound [GenericTheory] (h : q ∈ d.b.band) (i j) :
    |jac d.X q i j| ≤ 2 * d.b.len := by
  have p := d.size_b.len.pos
  rw [d.jacX_unit h, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos p, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (d.winglet_bound (d.band (d.roll_b h)) i j) p.le

lemma corresponds (h : q ∈ d.b.band) :
    Correspond d.σ generators d.b.gCart killing d.X q := by
  refine ⟨_,d.L,inv_ne_zero (pow_ne_zero 2 d.len_ne),d.L_ne,
    (d.ev_b h).mono fun y k => ⟨d.X_eq k, fun i => ?_⟩⟩
  change jac d.X y *ᵥ ev (fib i) = _
  fin_cases i
  · change _ *ᵥ ev 0 = _
    ext j
    simp [Fin.sum_univ_two, L, killing, d.jacX_zero k]
  · change _ *ᵥ ev 1 = _
    ext j
    simp [Fin.sum_univ_two, L, killing, d.jacX_one k]

end

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma killing_nice (q : V) (i) : Cal.niceV (killing i) q := by
  refine Cal.niceV_zoom.mpr ?_
  fin_cases i
  · exact .const _
  · have h := HolAt.id (x := q)
    exact holAt_pi_iff.mpr (v4 (.const _) (h.apply 2).neg (h.apply 1) (.const _))

def sterile : Prop :=
  ∀ x ∈ d.b.tube, ricci d.b.gCart x = 0 ∧ Z d.b.gCart x = 0

section

variable [ArcTheory] [GenericTheory] [Cal.ZoomTheory]

lemma circular [Ell.OrbitTheory] (vac : d.sterile) (h : q ∈ d.b.band) :
    Circular d.σ q := by
  have placed := d.σ_placed (d.band h)
  have hx := d.into_X h
  apply placed.facts.twist_iff.mp
  exact ((Ell.OrbitTheory.laws K).covariant (Cal.niceV_zoom.mpr (d.X_hol h)) (d.jacX_det h)
    placed.toIsMetricAt (d.cart_mesh (d.tubeC hx)).spot
    (fun _ => Cal.niceV_zoom.mpr (.const _)) (killing_nice _) (d.corresponds h)).mpr (vac _ hx).2

lemma vacuum_σ [EE.Theory] (vac : d.sterile) (h : q ∈ d.b.band) : ricci d.σ q = 0 := by
  have k := d.roll_b h
  have v := (vac _ (d.chart_tube k)).1
  rw [(d.σ_route (d.band h)).ricci_pull, pull,
    d.vacuum_g k (lam := 0) (by rw [v, zero_smul]), zero_mul, zero_smul, mul_zero, zero_mul]

variable [IntegrationTheory] [EE.Theory] [Ell.OrbitTheory]

lemma card_σ (vac : d.sterile) (h : q ∈ d.b.band) :
    Shell.Card d.a d.b d.r q := by
  have k := d.band h
  have r := d.roll_band k
  have match_pair (u v) :
      pair (d.σ q) u v = pair (d.b.g (d.rollUp q)) (ex d.L *ᵥ u) (ex d.L *ᵥ v) := by
    rw [d.σ_roll k, pair_conj]
  exact {
    placed := d.σ_placed k
    vacuum := d.vacuum_σ vac h
    circular := d.circular vac h
    kk := by rw [match_pair, d.roll_gust k, d.null r]
    ky := by rw [match_pair, d.roll_gust k, d.roll_yaw k, (d.charges r).1]
    yy := by rw [match_pair, d.roll_yaw k, d.length_Y r, d.roll_p, d.roll_s]
    bend_k := by rw [d.curvature_σ k, d.roll_gust k, d.geo_pitch r]
    bend_y := by
      rw [d.curvature_σ k, d.roll_gust k, d.roll_yaw k, d.σ_lapse k]
      simpa only [d.roll_p, d.roll_s] using d.bend r }

lemma shell [TransferTheory] [FilterTheory] (vac : d.sterile) :
    Shell.Holds d.a d.b d.r where
  card := d.card_σ vac
  regular := ⟨_,d.σ_rate.toAdapted⟩
  periodic h := d.σ_period (d.band h)

end

/-! ## Convexity test -/

/-- Unboosted map to the ambient belt chart. -/
def bank (q : V) := stack2 (top2 q) (d.pose q)

lemma bank_bot (q) : bot2 (d.bank q) = d.pose q := bot2_stack2 ..

lemma bankU (h : q ∈ d.u.band) : bot2 (d.bank q) ∈ d.U := by
  rw [d.bank_bot]
  exact d.poseU h

section

variable [ArcTheory]

lemma bank_hol (h : q ∈ d.u.band) : HolAt d.bank q := hol_stack (hol_t .id) (d.pose_hol h)

lemma jacBank (h : q ∈ d.u.band) : jac d.bank q = d.S q :=
  jac_eq_of_hasDifZ fun v => by
    rw [S, diag2_mulVec, Matrix.one_mulVec]
    exact diff_stack (diff_top .id) (d.pose_diff h _)

lemma bank_route [GenericTheory] (h : q ∈ d.u.band) : Route d.σ d.canvas d.bank q where
  hol := d.bank_hol h
  target := d.canvas_mesh (d.bankU h)
  jacDet := by rw [d.jacBank h]; exact (d.S_solid h).det
  eqn := (d.ev_band h).mono fun _ k => by rw [pull, canvas, d.bank_bot, d.jacBank k, d.σ_eq k]

lemma bank_s (h : q ∈ d.u.band) {v : V} (p : v 2 = 0) (s : v 3 = 1) :
    bot2 (jac d.bank q *ᵥ v) = d.r.zs (q 2) (q 3) := by
  have e : bot2 v = Pi.single 1 1 := ext2 p s
  rw [d.jacBank h, S, b_diag, d.D_eq (d.room h), e, cols_one]

lemma acceleration (h : q ∈ d.u.band) {v : V} (p : v 2 = 0) (s : v 3 = 1) :
    bot2 (difZ (jac d.bank) q v *ᵥ v) = difZ (d.r.zs (q 2)) (q 3) 1 := by
  have r := diff_bot (diff_vec ((jac_holAt (d.bank_hol h)).hasDifZ v) (.const v))
  rw [Matrix.mulVec_zero, add_zero] at r
  rw [← r.difZ]
  refine difZ_congr_line (.of_forall fun t => ?_)
  have e : (q + t • v) 2 = q 2 := by simp [p]
  have k : q + t • v ∈ d.u.band := by show d.u.Range _; rw [e]; exact h
  rw [d.bank_s k p s, e, Pi.add_apply, Pi.smul_apply, s]

variable [GenericTheory]

lemma gentle (h : bot2 q ∈ d.U) (i) :
    ∃ f : K, size (difZ d.canvas q (ev i) - f • d.canvas q) ≤ d.b.a / 10^12 := by
  rw [d.canvas_diff h]
  have z : ∃ f : K, size (difZ d.e (bot2 q) 0 - f • d.canvas q) ≤ d.b.a / 10^12 :=
    ⟨0, by
      rw [zero_smul, sub_zero, show difZ d.e (bot2 q) 0 = 0 from map_zero (d.e_hol h).difZLinear,
        size_zero]
      exact div_nonneg d.size_b.a.pos.le (by norm_num)⟩
  apply v4 _ _ _ _ i
  · rw [b_0]; exact z
  · rw [b_1]; exact z
  · rw [b_2]; exact d.back.gentle.first h 0
  · rw [b_3]; exact d.back.gentle.first h 1

lemma convexity (h : q ∈ d.u.band)
    (test : |d.r.bend (q 2) (q 3) - d.b.a * d.r.poseDet (q 2) (q 3)| ≤ d.b.a / 10^6)
    {v : V} (null : pair (d.σ q) v v = 0) (axial : |(d.σ q *ᵥ v) 1| ≤ 1)
    (p : v 2 = 0) (s : v 3 = 1) :
    |connection d.σ q v 2 / d.b.a - 1| ≤ 1 / 10000 := by
  let w := jac d.bank q *ᵥ v
  have ok := d.goodD (d.room h) (q 3)
  have sv := (d.σ_almost h).cone null axial p s
  have sw : size w ≤ 21 := by
    rw [show w = d.S q *ᵥ v by unfold w; rw [d.jacBank h]]
    exact (size_mulVec_le_of_le ok.ext_size sv).trans (by norm_num)
  have r := d.bank_route h
  have t : Almost (d.canvas (d.bank q)) := d.e_almost (d.bankU h)
  obtain ⟨f,err⟩ := t.connection_error r.target.hol d.size_b.a.pos (d.gentle (d.bankU h)) sw
    ((r.pairing v v).symm.trans null)
  have bs := congrArg bot2 (r.connect v)
  rw [b_add, d.acceleration h p s] at bs
  conv_lhs at bs => rw [d.jacBank h, S, b_diag, d.D_eq (d.room h)]
  rw [d.D_eq (d.room h)] at ok
  apply ok.bend d.size_b.a.pos test bs (f := f)
  rw [← d.bank_s h p s, ← b_smul, ← b_sub]
  have e := size_vector_le_iff.mp err
  exact size_vector_le_iff.mpr (v2 (e 2) (e 3))

end

/-! ## Pocket coordinates -/

set_option genSizeOf false in
set_option genInjectivity false in
structure Mark (d : Station) where
  pdag : K
  offR : K
  offL : K
  door : K

namespace Mark

variable {d : Station} (m : Mark d)

def ann : Ann K := ⟨d.b,m.pdag,m.offR,m.offL,m.door⟩

/-- Conversion to shell. -/
def flare (x : V) : V := Pi.single 2 m.pdag + d.b.a⁻¹ • x

lemma flare_p (x) : m.flare x 2 = m.ann.atDepth (x 2) := by
  simp [flare, Ann.atDepth, ann, div_eq_mul_inv, mul_comm]

lemma flare_s (x) : m.flare x 3 = x 3 / d.b.a := by
  simp [flare, div_eq_mul_inv, mul_comm]

lemma pocket : m.ann.pocket = d.rollUp ∘ m.flare := by
  funext x
  rw [Function.comp_apply]
  apply halves
  · rw [rollUp, t_ex, L]
    ext i; rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [Ann.pocket, ann, Spine.pocketUnit, top2, flare, div_eq_mul_inv] <;> ring
  · rw [rollUp, b_ex]
    exact ext2 (m.flare_p x).symm (m.flare_s x).symm

lemma chart : m.ann.pocketChart = d.X ∘ m.flare := by rw [Ann.pocketChart, m.pocket]; rfl

variable {x : V}

lemma flare_b (h : x ∈ m.ann.pocketBand) : m.flare x ∈ d.b.band := by
  show d.b.Wide _
  rw [m.flare_p]
  exact h

lemma flare_hol (x) : HolAt m.flare x :=
  (HolAt.const _).add ((HolAt.const _).smul .id)

lemma flare_diff (x v) : HasDifZ m.flare x v (d.b.a⁻¹ • v) :=
  correct ((HasDifZ.const _).add ((HasDifZ.const _).smul .id)) (by simp)

lemma jacFlare (x) : jac m.flare x = d.b.a⁻¹ • 1 :=
  jac_eq_of_hasDifZ fun v => by rw [Matrix.smul_mulVec, Matrix.one_mulVec]; exact m.flare_diff x v

variable [ArcTheory]

lemma flare_shift : ShiftRate d.w m.ann.pocketBand m.flare :=
  (ShiftRate.const _).add (((ShiftRate.id le_rfl).const_smul d.size_b.a.inv d.hw).mono (zero_add _).le)

lemma g (h : m.flare x ∈ d.u.band) :
    m.ann.gPocket x = d.σ (m.flare x) := by
  rw [Ann.gPocket, m.pocket, pull,
    jac_comp (d.roll_hol _) (m.flare_hol _), d.jacRoll, m.jacFlare,
    Matrix.mul_smul, mul_one, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc,
    Matrix.mul_smul, smul_smul d.b.a⁻¹, ← pow_two, inv_pow,
    show m.ann.a = d.b.a from rfl, smul_inv_smul₀ (pow_ne_zero _ d.size_b.a.pos.ne')]
  exact (d.σ_roll h).symm

lemma g_b (h : x ∈ m.ann.pocketBand) : m.ann.gPocket x = d.σ (m.flare x) :=
  m.g (d.band (m.flare_b h))

lemma rate [TransferTheory] [FilterTheory] :
    Rate (d.w + 11*d.w) m.ann.pocketBand m.ann.gPocket := by
  have hw := d.hw
  refine (d.σ_rate.comp_shift m.flare_shift (fun _ => m.flare_b) hw (by positivity)).congr
    fun x h y k => (m.g (d.band_disc (m.flare_b h)
      (m.flare_shift.diff x h y (disc_anti (by linarith) k)))).symm

/-! ### Jacobian data -/

lemma jacPocket (h : x ∈ m.ann.pocketBand) :
    jac m.ann.pocketChart x = d.b.a⁻¹ • jac d.X (m.flare x) := by
  rw [m.chart, jac_comp (d.X_hol (m.flare_b h)) (m.flare_hol x),
    m.jacFlare, Matrix.mul_smul, mul_one]

lemma axis (h : x ∈ m.ann.pocketBand) (i) :
    jac m.ann.pocketChart x i 1 = d.b.pocketUnit / 3 * AxK.axis (m.ann.pocketChart x) i := by
  rw [m.jacPocket h, Matrix.smul_apply, d.jacX_one (m.flare_b h), m.chart, Function.comp_apply,
    Spine.pocketUnit, smul_eq_mul, div_eq_mul_inv d.b.len d.b.a]
  ring

lemma time (h : x ∈ m.ann.pocketBand) :
    jac m.ann.pocketChart x 0 = Pi.single 0 (d.b.pocketUnit * d.b.red) := by
  have loc : (fun y => m.ann.pocketChart y 0) =ᶠ[nhdsZ x]
      fun y => y 0 * (d.b.pocketUnit * d.b.red) :=
    ((m.flare_hol x).contAtZ.tendsto.eventually (d.ev_b (m.flare_b h))).mono fun y k => by
      have b : m.ann.pocket y ∈ d.b.band := by rw [m.pocket]; exact d.roll_b k
      exact (d.card.time b).trans (mul_assoc ..)
  ext j
  rw [jac, Matrix.of_apply, difZ_congr loc,
    (((HasDifZ.id (x := x)).apply 0).mul (.const _)).difZ]
  simp [Pi.single_apply, eq_comm]

omit [ArcTheory] in
lemma mirror (h : x ∈ m.ann.pocketBand) :
    m.ann.pocketChart (flip x) = AxK.rev (m.ann.pocketChart x) := by
  have e : m.ann.pocket (flip x) = flip (m.ann.pocket x) := by
    simp [Ann.pocket, flip, neg_div]
  rw [Ann.pocketChart, Function.comp_apply, e]
  exact d.card.chart_flip (q := m.ann.pocket x) h

variable [GenericTheory]

lemma bound (h : x ∈ m.ann.pocketBand) (i j) :
    |jac m.ann.pocketChart x i j| ≤ 2 * d.b.pocketUnit := by
  have a := inv_pos.mpr d.size_b.a.pos
  rw [m.jacPocket h, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos a,
    Spine.pocketUnit, div_eq_inv_mul, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (d.jacX_bound (m.flare_b h) i j) a.le

lemma close (h : x ∈ m.ann.pocketBand) : Almost (m.ann.gPocket x) := by
  rw [m.g_b h]
  exact d.σ_almost (d.band (m.flare_b h))

lemma diff (h : x ∈ m.ann.pocketBand) (v) :
    difZ m.ann.gPocket x v = d.b.a⁻¹ • difZ d.σ (m.flare x) v := by
  have k := d.band (m.flare_b h)
  have e : m.ann.gPocket =ᶠ[nhdsZ x] fun y => d.σ (m.flare y) :=
    ((m.flare_hol x).contAtZ.tendsto.eventually (d.ev_band k)).mono fun _ hy => m.g hy
  have j := (d.σ_mesh k).hol
  rw [difZ_congr e, ((m.flare_diff x v).comp j).difZ, j.difZ_dir_smul]

lemma scale_conn (h : x ∈ m.ann.pocketBand) (v) :
    connection m.ann.gPocket x v = d.b.a⁻¹ • connection d.σ (m.flare x) v := by
  simp only [connection, m.g_b h, m.diff h, Matrix.smul_mulVec, pair_scale]
  conv_rhs => rw [← Matrix.mulVec_smul, smul_sub]
  congr 2
  ext i; rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

lemma convex (bends : Bends d.r m.ann d.w)
    (near : d.b.Near (m.ann.atDepth (x 2))) (pocket : m.ann.Pocket (x 3 / d.b.a))
    (v) (null : pair (m.ann.gPocket x) v v = 0) (axial : |(m.ann.gPocket x *ᵥ v) 1| ≤ 1)
    (p : v 2 = 0) (s : v 3 = 1) :
    |connection m.ann.gPocket x v 2 - 1| ≤ 1 / 10000 := by
  have h : x ∈ m.ann.pocketBand := d.wide_by_near near
  rw [m.g_b h] at null axial
  rw [m.scale_conn h, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  refine d.convexity (d.band (m.flare_b h)) ?_ null axial p s
  rw [m.flare_p, m.flare_s]
  exact bends.test near pocket

lemma wider (bends : Bends d.r m.ann d.w) : m.ann.Wider d.a.mag := by
  obtain ⟨_,v,_⟩ := d.rig.prices
  have b : d.a.mag.pow (s 610) ≤ 1 := by
    rw [← v.zero]; exact v.anti.antitone (by positivity)
  exact fun _ near pocket x null axial p s =>
    (m.convex bends near pocket x null (axial.trans b) p s).trans (by norm_num)

lemma pockets [TransferTheory] [FilterTheory] (bends : Bends d.r m.ann d.w) :
    m.ann.Pockets (cost d.w) where
  pdag := bends.pdag
  door := bends.door.mono d.tend
  quiet_lt_door := bends.quiet
  offR := bends.offR
  offL := bends.offL
  close h i j := (size_matrixK_le_iff.mp (m.close h) i j).trans (by norm_num)
  convex near pocket v null axial :=
    m.convex bends near pocket v null (by rw [axial,abs_zero]; exact zero_le_one)
  pocket_reg := m.rate.mono (by unfold cost; linarith only [d.hw])
  pocket_inv_reg :=
    (m.rate.matrix_inv (fun _ h => (m.close h).solid.low) (by linarith only [d.hw]) le_rfl).mono
      (by rw [Fintype.card_fin, Nat.cast_ofNat, cost]; linarith only [d.hw])
  pocket_symm h := by rw [m.g_b h]; exact (d.σ_mesh (d.band (m.flare_b h))).sym
  pocket_time := m.time
  pocket_axis := m.axis
  pocket_jac := m.bound
  pocket_flip := m.mirror

end Mark

/-! ## Assembly -/

lemma results [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [Cal.ZoomTheory] [EE.Theory] [Ell.OrbitTheory] : Results d.a d.b d.r d.w where
  regular := d.regular
  boosted := d.boosted
  pockets := by
    rintro ⟨_,pdag,offR,offL,door⟩ rfl bends
    let m : Mark d := ⟨pdag,offR,offL,door⟩
    exact ⟨⟨d.regular, m.pockets bends⟩, m.wider bends⟩
  plane vac _ := d.plane_law vac
  flown _ := d.flown
  shell := d.shell
  momentum h := d.momentum (d.band h)

end Station

/-- The wing construction. Take the scale small enough for the belt
geometry, then apply the station result in each zoom. -/
@[instance_reducible] def fly
    [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [Cal.ZoomTheory] [EE.Theory] [Ell.OrbitTheory] [Belt.Geometry] : Theory where
  δ := Belt.Geometry.small.choose
  pos := Belt.Geometry.small.choose_spec.1
  solve {_} {u a b r U w} h e := by
    obtain ⟨t,v,_⟩ := h.rig.prices
    have H : 1 ≤ εVal := by
      have g : 2 ≤ s 300 :=
        ((Nat.succ_le_of_lt (s_pos (q := 0) (by decide))).trans_lt (Slot.lt_step _)).trans_le
          (s_step (by decide) (by decide) (by decide))
      rw [εVal, le_div_iff₀ (by norm_num), one_mul]
      exact_mod_cast g
    have belt := Belt.Geometry.small.choose_spec.2 a t v ((v.anti.antitone H).trans e.le)
    exact Station.results ⟨u,a,b,r,U,w,_,h,belt⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Glide.Wing.fly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Wing
