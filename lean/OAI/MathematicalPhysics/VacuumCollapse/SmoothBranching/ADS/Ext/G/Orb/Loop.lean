module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorShellSky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.Yaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorTempo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Stationary chart

* Loop: Stationary optical normalization
* Sight: Sight of the stationary photon manifold
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

/-!
## Loop: Stationary optical normalization

* Change of the root under a frame transformation (`Pull`).
* Motion laws: axisymmetry, stationarity, reflections and homogeneity.
  A Hamiltonian transforms with weight l and a generator with signed
  weight l·e. In particular the residual in shifted coordinates
  transforms as a Hamiltonian.
* Switching from shifted variables on the BL side to round variables
  on the physical side. The round mixed generator is `writeA`; the
  change on the target side is only of energy units (`writeH`).
* `Spy` packages our goal for a local normalization: exact solution on
  the stationary window, including motion laws, normal compatibility and
  extension of the generator. Converts to the `Tor.Station.Work` interface.
* Construction by Picard. For input error F the two corrections
  come from the fast inverse. They preserve the amplitude estimates.
  `loop` adds the exact residual to F; output is given to leading
  order by the metric perturbation alone, because the advection
  terms cancel. Cauchy estimates (analytic dependence on lines) give
  contraction, hence convergence, in an isotropic norm requiring none
  of the sharper amplitude estimates. Iterating from zero maintains
  the sharper estimates; they're closed, so persist at solution.
* Apply inlay (embedding the solution in archived fields) and
  finish by verifying the sharp yaw requirements of the chart.
  This supplies a stationary chart along with chart facts and
  registration — that it comes from a solution with the amplitude
  estimates and motion laws.
-/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK

variable [Request] [Design] [Block]

/-- Change of frame fixing dt, plus scaling. -/
structure Pull (g g' J : KMat 4 4) (p p' : KV 3) (l : K) : Prop where
  frame : g' = Jᵀ * g * J
  dt : Jᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1
  det : IsUnit J.det
  move : ktx 0 p' = l • (Jᵀ *ᵥ ktx 0 p)
  pos : 0 < l

namespace Pull
variable {g g' J : KMat 4 4} {p p' : KV 3} {l : K} (h : Pull g g' J p p' l)
include h

theorem matrix : J * g'⁻¹ * Jᵀ = g⁻¹ := by
  rw [h.frame, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ h.det,
    Matrix.mul_inv_rev, Matrix.nonsing_inv_mul_cancel_right]
  rw [Matrix.det_transpose]; exact h.det

theorem raise (x : KV 4) : J *ᵥ (g'⁻¹ *ᵥ (Jᵀ *ᵥ x)) = g⁻¹ *ᵥ x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.matrix]

theorem pair (x y : KV 4) : (Jᵀ *ᵥ x) ⬝ᵥ  (g'⁻¹ *ᵥ (Jᵀ *ᵥ y)) = x ⬝ᵥ  (g⁻¹ *ᵥ y) := by
  rw [← h.raise, Matrix.dotProduct_mulVec x, Matrix.mulVec_transpose]

theorem root_eq : root g' p' = l * root g p := by
  have a := h.pair (Pi.single 0 1) (Pi.single 0 1)
  have b := h.pair (Pi.single 0 1) (ktx 0 p)
  simp only [h.dt, single_dotProduct, one_mul] at a b
  simp at a
  unfold root
  dsimp only
  rw [h.move, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h.pair, Pi.smul_apply, b, a]
  simp only [smul_eq_mul]
  rw [mul_pow, ← mul_assoc l, ← sq, mul_left_comm (g⁻¹ 0 0), ← mul_sub,
    K.sqrt_mul (sq_nonneg _), K.sqrt_sq h.pos.le, ← mul_sub, mul_div_assoc]

omit h in
theorem split (q : KV 3) (x : K) : cov q x = ktx 0 q - x • Pi.single 0 1 := by
  funext i
  cases i using Fin.cases <;> simp [cov, ktx]

theorem ray_eq : J *ᵥ ray g' p' = l • ray g p := by
  rw [ray, ray, Orb.raise, Orb.raise, h.root_eq, split, h.move, split, mul_smul, ← smul_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [← h.raise, Matrix.mulVec_sub Jᵀ, Matrix.mulVec_smul, h.dt]

end Pull

def tf (e : K) : KMat 4 4 := Matrix.diagonal (vec4 1 1 e e)

def yy (d : K) : KMat 4 4 := Matrix.diagonal (vec4 1 1 1 d)

def angles (m : Motion) : KV 4 := vec4 1 1 m.e (m.e * m.d)

def flipM (m : Motion) : KMat 4 4 := Matrix.diagonal (angles m)

theorem vec_ones : (vec4 (1 : K) 1 1 1) = (fun _ => 1) := by funext i; fin_cases i <;> rfl

variable (m : Motion) (z : TS K)

theorem flip_split : flipM m = tf m.e * yy m.d := by
  unfold flipM angles tf yy; rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> simp

theorem flip_sq : flipM m * flipM m = 1 := by
  unfold flipM angles; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; simp only [← sq]
  fin_cases i <;> simp [mul_pow, m.e_sq, m.d_sq]

theorem flip_dt : (flipM m)ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext i; simp only [flipM, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, Pi.single_apply]
  split
  · subst i; exact one_mul _
  · exact mul_zero _

theorem flip_momentum :
    ktx 0 (m.act z).2.2 = m.l • ((flipM m)ᵀ *ᵥ ktx 0 z.2.2) := by
  funext i; simp only [flipM, Matrix.diagonal_transpose, Pi.smul_apply,
    Matrix.mulVec_diagonal, smul_eq_mul, angles]
  cases i using Fin.cases
  · simp [ktx]
  rename_i j; simp only [ktx, Fin.cons_succ]
  fin_cases j <;> simp [m.pφ_act, m.pr_act, m.py_act, mul_assoc]

theorem det_unit {A B : KMat 4 4} (h : A * B = 1) : IsUnit A.det :=
  IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h, Matrix.det_one] : A.det * B.det = 1)

section
variable [Aurora] [Aurora.Sound] (h : here z ∈ yard)
include h

theorem tf_sky : (tf m.e)ᵀ * sky (here z) * tf m.e = sky (here z) := by
  rw [tf, Matrix.diagonal_transpose]
  rcases m.e_or with a|a
  · rw [a, vec_ones, Matrix.diagonal_one, one_mul, mul_one]
  rw [a, show Matrix.diagonal _ = -revTF from ?_, neg_mul, neg_mul,
    mul_neg, neg_neg, ← Sound.reflect_tf _ h]
  · congr 1; funext i; rw [revTF, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [here]
  · rw [revTF, Matrix.diagonal_neg]
    congr 1; funext i; fin_cases i <;> simp

theorem sky_frame : sky (here (m.act z)) = (flipM m)ᵀ * sky (here z) * flipM m := by
  rw [flip_split, Matrix.transpose_mul, mul_assoc _ _ (sky _), mul_assoc,
    ← mul_assoc ((tf _)ᵀ * sky _), tf_sky m z h, ← mul_assoc, yy, Matrix.diagonal_transpose]
  rw [here, m.y_act, m.c_act, m.r_act]
  rcases m.d_or with a|a
  · rw [a, one_mul, vec_ones, Matrix.diagonal_one, one_mul, mul_one]; rfl
  rw [a, ← revY, ← Sound.reflect_y _ h]
  congr 1; funext i; rw [revY, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [here]

theorem nilK_act : nilK (m.act z) = m.l * nilK z := by
  unfold nilK
  rw [Pull.root_eq ⟨sky_frame m z h, flip_dt m, det_unit (flip_sq m), flip_momentum m z, m.pos⟩,
    mul_div_assoc]
end

theorem iris_act : iris (m.act z) = m.l * m.e * iris z := by
  unfold iris; rw [m.I_act, m.u_act, m.v_act]
  rcases m.d_or with h|h <;> rw [h] <;> karith

theorem model_act : model (m.act z) = m.l * model z := by
  unfold model drag spinUp normalQ
  rw [m.I_act, m.c_act, m.pr_act, m.r_act, m.pφ_act]
  rw [mul_pow, mul_pow, m.e_sq, mul_one, mul_left_comm 2, sq m.l, mul_assoc m.l,
    mul_left_comm 3, mul_div_mul_left _ _ m.pos.ne']
  karith

theorem act_add_r (t : K) : m.act (z + t • ex 1) = m.act z + t • ex 1 := by
  rw [m.act_add, m.lin_smul, m.lin_ex, show m.sx 1 = 1 from rfl, one_smul]

theorem mast_act : mast (m.act z) = m.act (mast z) := by rw [mast, mast, m.c_act, act_add_r]

variable [ArcTheory] [ElemTheory] {z} {D : Set (TS K)} {B J : FieldK} {sharp : Bool}

theorem kick_act (h : m.Link (m.l * m.e) B B z) (a : z.Crown) (b : (m.act z).Crown) :
    mirror B (m.act z) = m.act (mirror B z) ∧ send B (m.act z) = m.act (send B z) := by
  have c : m.Link 1 TS.c TS.c z :=
    ⟨a.holAt_c, b.holAt_c, Filter.Eventually.of_forall fun _ => by rw [m.c_act, one_mul]⟩
  have l : m.Link (m.l * m.e) iris iris z :=
    ⟨iris_fringe.holAt cozy_daylight a, iris_fringe.holAt cozy_daylight b,
      Filter.Eventually.of_forall (iris_act m)⟩
  have r : pr₁ (m.act z) + radial (gradTS B (m.act z)) = m.l * m.e *
    (pr₁ z + radial (gradTS B z)) := by
    rw [m.pr_act, h.grad_x, mul_add, Motion.sp, show m.sx 1 = 1 from rfl, mul_one]
  constructor
  · rw [mirror, mirror, m.act_add]
    congr 1
    refine Prod.ext (mul_zero _).symm
      (Prod.ext (funext fun i => ?_) (funext fun _ => (mul_zero _).symm))
    have e := c.ep i; rw [one_mul] at e
    simp only [dx, kick, Prod.snd_sub, Pi.sub_apply, Prod.snd_add, Pi.add_apply,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Motion.lin]
    rw [h.grad_p, l.grad_p, r, ← e, ← m.sp_sx i]
    karith
  · suffices aim B (m.act z) = m.act
      (aim B z) by rw [send, send, act_add_r, jump, this, m.c_act, m.c_act]; rfl
    rw [aim, aim, m.act_add]
    congr 1
    refine Prod.ext (mul_zero _).symm
      (Prod.ext (funext fun _ => (mul_zero _).symm) (funext fun i => ?_))
    have e := c.ex i; rw [one_mul] at e
    simp only [dp, kick, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Motion.lin]
    rw [h.grad_x, l.grad_x, r, ← e, ← m.sp_sx i]
    karith

theorem mirror_send_act (r : Region D) (g : Glint D sharp B) (b : m.Law D (m.l * m.e) B)
    (a : z ∈ D) (a' : m.act z ∈ D) :
    mirror B (m.act z) = m.act (mirror B z) ∧ send B (m.act z) = m.act (send B z) :=
  kick_act m (b.link (r.wide.near a) (r.wide.near a') (g.hol r a) (g.hol r a'))
    (r.crown _ a) (r.crown _ a')

theorem ship_act (r : Region D) (g : Glint D true B) (b : m.Law D (m.l * m.e) B)
    (M : MapsTo m.act D D) (a : z ∈ D) :
    ship B (m.act z) = m.act (ship B z) := by
  have d : castBack B z ∈ D := (g.returnTrip r).mem a
  obtain ⟨p, q⟩ := mirror_send_act m r g b d (M d)
  rw [show mirror B (castBack B z) = z from (g.glass r).right a] at p
  rw [ship, ship, emitFrom, castBack, ← p, (g.glass r).left (M d), q, mast_act]
  rfl

variable [Aurora] [Aurora.Sound]

theorem residual_law (r : Vista D) (g : Glint D sharp B) (b : m.Law D (m.l * m.e) B)
    (j : m.Law D m.l J) : m.Law D m.l (residual B J) := by
  intro z a a'
  obtain ⟨p, q⟩ := mirror_send_act m r.toRegion g b a a'
  have f y := r.thick y
  have v : ∀ y ∈ D, mirror B y ∈ D := fun _ h => f _ h (g.face r.toRegion h)
  rw [residual, residual, p, q, nilK_act m _ (r.yard (f _ a (g.emit r.toRegion a))),
    goal, model_act, j (v _ a) (p ▸ v _ a'), goal]; karith

theorem lifts_nilK [Silo.Warden.LowTheory] (r : Vista D) : LiftsOn nilK D := by
  have a := Sound.reg.lifts.comp (light_here.lift.mono r.sub) (fun _ h => subset_kThick (r.yard h))
  have d : MapsTo (fun z => (sky (here z), z.2.2)) D Gate.domain := by
    intro x h
    have s := Sway.const (k := 0) (r.crown _ h) (r.rad _ h) (r.normal _ h)
    exact Gate.healthy (healthy_sky (r.yard h) (r.crown _ h).cos_low) ⟨s.p_swing.front, s.p_low⟩
  have b := Gate.fringe.lift.comp (a.pair LiftsOn.id.snd.snd) d
  exact b.div (.const nu) (fun _ _ => nu_pos.ne')

/-! ### To round coordinates -/

variable [Aria] [Aria.Sound]
open Aria (booth)

def writeA (B : FieldK) (z : TS K) : K :=
  booth.initialA z + iris (booth.east z) + B (booth.east z)

structure BoothPoint (B : FieldK) (z : TS K) : Prop where
  crown : z.Crown
  hol : HolAt B (booth.east z)

namespace BoothPoint
variable (a : BoothPoint B z)
include a

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem stripY : lat z ∈ strip := Fog.of_le (by karith [a.crown.lat, pi_bounds.2])

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem east : (booth.east z).Crown := a.crown.slideR _

theorem offset (v : TS K) :
    difZ booth.offset z v = Aurora.slope (lat z) * (lat v) - spin * difZ TS.c (booth.east z) v := by
  unfold Booth.offset
  have h : HolAt booth.boost (lat z) := (Aria.tune.quiet a.stripY).hol
  have c : difZ TS.c z v = difZ TS.c (booth.east z) v := by rfl
  rw [((h.hasDifZ_comp (f := fun z : TS K => lat z) ((HasDifZ.id.snd.fst.apply 2))).sub
    ((HasDifZ.const _).mul (a.crown.holAt_c.hasDifZ v))).difZ, c,
      zero_mul, zero_add, Aria.Sound.scale_eq]
  congr 1
  simpa [smul_eq_mul, Aurora.slope, mul_comm,
    difZ_congr (locally_boost a.stripY)] using h.difZ_dir_smul (lat v) 1

theorem slope (v : TS K) :
    difZ (writeA B) z v = v.pair (kick B (booth.east z)) + booth.offset z * (pr₁ v) +
      Aurora.slope (lat z) * pr₁ (send B (booth.east z)) * (lat v) := by
  have o := (Aria.holAt_offset a.crown).hasDifZ v
  have d : HasDifZ booth.east z v (v + difZ booth.offset z v • ex 1) := by
    unfold Booth.east; simp only [slideR_eq]
    simpa using HasDifZ.id.add (o.smul (.const (ex 1)))
  have i := iris_fringe.holAt cozy_daylight a.east
  have lead : HasDifZ booth.initialA z v _ := o.mul (HasDifZ.id.snd.snd.apply 1)
  unfold writeA
  rw [(((lead.add (d.comp i)).add (d.comp a.hol))).difZ,
    i.difZ_dir_add, a.hol.difZ_dir_add, i.difZ_dir_smul, a.hol.difZ_dir_smul,
      (angle_zero _ (ex 1) rfl rfl rfl).1,
    smul_zero, add_zero, kick_pair a.east a.hol, send_pr, a.offset, smul_eq_mul,
    show pr₁ (booth.east z) = pr₁ z from rfl]
  rw [show radial (gradTS B (booth.east z)) = difZ B (booth.east z) (ex 1) from rfl]
  karith

theorem clock : (gradTS (writeA B) z).1 = difZ B (booth.east z) tick := by
  change difZ _ _ tick = _
  rw [a.slope, ← kick_t]
  simp [tick, pair]

theorem cast : z.castTo (writeA B) = mirror B (booth.east z) := by
  refine Prod.ext (add_zero _).symm (Prod.ext (funext fun i => ?_) (add_zero _).symm)
  change z.2.1 i + difZ _ _ (ep i) = (booth.east z).2.1 i + _
  rw [a.slope]
  conv => rhs; lhs; rw [Booth.east, slideR_eq]
  simp [pair, ep, ex, Pi.single_apply, eq_comm (a := i), dx, add_assoc]
  karith

theorem momentum (i : Fin 3) :
    (z.2.2 + (gradTS (writeA B) z).2.1) i = (send B (booth.east z)).2.2 i +
      (if i = 2 then Aurora.slope (lat z) * pr₁ (send B (booth.east z)) else 0) := by
  change z.2.2 i + difZ _ _ (ex i) = _
  rw [a.slope]
  generalize h : pr₁ (send B (booth.east z)) = p
  simp [pair, send, aim, dp, ex, show (booth.east z).2.2 = z.2.2 from rfl]
  simp [Pi.single_apply, eq_comm (a := i), mul_ite, add_assoc]

omit a [Aurora] [Aurora.Sound] [Aria] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem loc_out (z : TS K) :
    (mast z).loc = vec4 z.1 (lon z) (here z 2) (here z 3) := by
  funext i; fin_cases i <;> simp [loc, mast, ktx, here, ex]
  · change z.2.1 1 + spin * z.c * 1 = _; simp
  · change z.2.1 2 + spin * z.c * 0 = _; simp

omit a [Aurora] [Aurora.Sound] [Aria] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem loc_send (z : TS K) : (mast (send B z)).loc = (mast z).loc := by
  rw [mast_send]
  simp [loc, mast, dp]

omit a [Aurora.Sound] [ArcTheory] [ElemTheory] in
theorem loc_east (h : lat z ∈ strip) :
    (mast (booth.east z)).loc = port z.loc := by
  rw [loc_out, here, show (booth.east z).c = z.c from rfl]
  change vec4 _ _ (_ + booth.offset z + spin * z.c) _ = _
  rw [Booth.offset, Aria.Sound.scale_eq, Aria.Sound.boost_eq _ (strip_two h),
    ← add_sub_assoc, sub_add_cancel]
  rfl

omit a [Aurora] [Aurora.Sound] [Aria] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem jac_action (x : K) (v : KV 4) :
    (1 + x • Aurora.dent)ᵀ *ᵥ v = v + Pi.single 3 (x * v 2) := by
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Aurora.dent,
    Matrix.transpose_single, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.single_mulVec]
  simp [Pi.single]; funext i; simp [Function.update_apply, mul_ite]

theorem pull (h : here (send B (booth.east z)) ∈ yard) :
    Pull (sky (here (send B (booth.east z)))) (Aurora.round z.loc)
      (1 + Aurora.slope (lat z) • Aurora.dent)
      (send B (booth.east z)).2.2 (z.2.2 + (gradTS (writeA B) z).2.1) 1 := by
  refine ⟨?_, ?_, ?_, ?_, one_pos⟩
  · unfold Aurora.round
    rw [jac_port (show z.loc 3 ∈ strip from a.stripY)]
    dsimp only
    rw [← loc_east a.stripY, ← loc_send (B := B), loc_out, Sound.stationary _ h]
    rfl
  · rw [jac_action]
    simp
  · refine det_unit (B := 1 - Aurora.slope (lat z) • Aurora.dent) ?_
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm,
      Aurora.dent, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    simp
  · rw [one_smul, jac_action]
    funext i
    cases i using Fin.cases
    · simp [ktx]
    rename_i j
    rw [ktx, Fin.cons_succ, a.momentum]
    fin_cases j <;> rfl

theorem energy (h : here (send B (booth.east z)) ∈ yard) :
    root (Aurora.round z.loc) (z.2.2 + (gradTS (writeA B) z).2.1) =
      nu * nilK (send B (booth.east z)) := by
  rw [(a.pull h).root_eq, nilK, mul_div_cancel₀ _ nu_pos.ne', one_mul]

end BoothPoint

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem writeA_straight (h : Straight B) : Straight (writeA B) := by
  have l : Level booth.offset := fun _ => rfl
  have i : Level iris := fun _ => rfl
  intro z
  obtain ⟨a, b, e⟩ := h (booth.east z)
  refine ⟨a, b + booth.offset z, fun x y => ?_⟩
  have g : booth.east (z + hop x y) = booth.east z + hop x y := by
    rw [Booth.east, Booth.east, slideR_eq, slideR_eq, l.hop, add_right_comm]
  rw [writeA, g, i.hop, e, writeA]
  change booth.offset _ * pr₁ (z + hop x y) + _ + _ = booth.offset z * pr₁ z + _ + _ + _
  rw [l.hop, show pr₁ (z + hop x y) = pr₁ z + y from by simp [hop, TS.«radial», vertical, ex, ep]]
  karith

omit [ArcTheory] [ElemTheory] in
theorem writeA_law {D' : Set (TS K)} (s : ∀ z ∈ D, lat z ∈ strip) (moved : MapsTo booth.east D D')
    (law : m.Law D' (m.l * m.e) B) : m.Law D (m.l * m.e) (writeA B) := by
  intro z h k
  have eq : booth.boost (lat (m.act z)) = booth.boost (lat z) := by
    rw [Aria.Sound.boost_eq _ (strip_two (s _ k)),
      Aria.Sound.boost_eq _ (strip_two (s _ h)), m.y_act]
    rcases m.d_or with p|p
    · rw [p, one_mul]
    · rw [p, neg_one_mul, Sound.boost_even]
  have e : booth.east (m.act z) = m.act (booth.east z) := Booth.east_motion (by rwa [← m.y_act])
  rw [writeA, writeA, e, iris_act, law (moved h) (e ▸ moved k)]
  change booth.offset _ * pr₁ (m.act z) + _ + _ = _ * (booth.offset z * pr₁ z + _ + _)
  rw [Booth.offset, eq, m.c_act, m.pr_act, Booth.offset]
  karith
end

/-! ### Writing up a local solution -/

section
open ZoomCalc Set
open scoped FastAdd Rapid Slots Matrix
open Tor TS Aurora Tor.Station
open Aria (booth)

variable [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound]
    [Aria.Sound] [ArcTheory] [ElemTheory]

abbrev stageD := table.deep.s

omit [ElemTheory] in
theorem pad_stageD : table.deep = (Mesh.disc W stageD).pad := congrArg _ (sweep_disc W stageD)

theorem vista : Vista stageD where
  crown _ e := table.crown e
  rad _ e := table.r.price e
  normal _ e := table.p.price e
  thick _ e := (table.cozy.disc e).trans (table.cozy.sub e)
  yard z e := by
    have h : table.Hole (booth.back z) := table.back.maps e
    have d := Aria.yard table.look.aperture h
    change port (booth.back z).loc ∈ Aurora.yard at d
    rw [← BoothPoint.loc_east h.strip, Booth.east_back, BoothPoint.loc_out] at d
    exact d

variable {z : TS K}

omit [ElemTheory] in
theorem toLong (e : z ∈ stageD) : table.Long z := (Pad.Map.of_le table.deep_long).maps e

omit [ElemTheory] in
theorem foot_stage (e : z ∈ stageD) : z.foot ∈ stageD := table.foot.maps e

variable {B J : FieldK}

def Bilge (B : FieldK) : Prop := ∀ m : Motion, m.Law stageD (m.l * m.e) B

section

omit [ElemTheory]

theorem drift_stage (e : z ∈ stageD) {d : TS K} (h : d.Drift) :
    z + d ∈ stageD := Booth.Thick.drift e h

theorem Bilge.drift (b : Bilge B) (e : z ∈ stageD) {d : TS K} (h : d.Drift) : B (z + d) = B z := by
  have l : (Motion.shift d.1 (lon d)).Law stageD 1 B := by
    simpa [Motion.shift] using b (Motion.shift d.1 (lon d))
  rw [h.eq_slide]
  exact shift_law.mp l e (drift_stage e (slide_drift ..))

theorem Bilge.quiet (b : Bilge B) (e : z ∈ stageD) {d : TS K} (h : d.Drift) : difZ B z d = 0 := by
  rw [← difZ_const (B z) z d]
  apply difZ_congr_line; filter_upwards with t
  apply b.drift e
  constructor <;> simp [h.r, h.y, h.p]

theorem Bilge.hush (b : Bilge B) (z) (e : z ∈ stageD) : difZ B z
    (ex 0) = 0 := b.quiet e ⟨rfl, rfl, rfl⟩
end

def writeH (J : FieldK) (z : TS K) : K := nu * goal J z

structure Spy (B J : FieldK) : Prop extends Transit stageD B J where
  bowsprit : Fringe table.long reserve B
  straight : Straight B
  motion : ∀ m : Motion, m.Law table.long.s (m.l * m.e) B
  target_motion : ∀ m : Motion, m.Law stageD m.l J
  foot : ∀ z ∈ stageD, NoTilt J z.foot
  invariant : ∀ z ∈ stageD, ∀ θ φ, J (z.foot.rotor θ φ) = J z.foot

theorem iris_flat : Fringe table.flat (2 * S) iris :=
  iris_fringe.comp ((table.fee.light.mono Tor.width_pos.le).map (fun _ => table.crown))

def plate : FieldK := booth.initialA + iris

theorem plate_flat : Fringe table.flat 0 plate :=
  (table.initialA.mono (show 0 ≤ S + S by price [])).add (iris_flat.mono (by price []))

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem writeA_sum (B : FieldK) : writeA B = plate + (fun z => B (booth.east z)) := rfl
namespace Spy
variable (a : Spy B J)
include a

omit [ElemTheory] in
theorem bilge : Bilge B := fun m => (a.motion m).mono (fun _ => toLong)

theorem writeA_motion (m : Motion) : m.Law table.flat.s (m.l * m.e) (writeA B) :=
  writeA_law m (fun _ => Booth.Thick.strip) table.east_long.maps (a.motion m)

theorem tailA : Fringe table.flat reserve (fun z => B (booth.east z)) :=
  a.bowsprit.comp table.east_long

theorem gen_ribbon : Ribbon table.flat shifts 0 (writeA B) where
  toFringe := plate_flat.add (a.tailA.mono (by price []))
  law {m} e := by simpa only [e.1, mul_one] using a.writeA_motion m

theorem gradient (e : table.Flat z) : Price polish
    (gradTS (writeA B) z - gradTS booth.initialA z) := by
  rw [writeA_sum, gradTS_add (plate_flat.holAt table.cozy e) (a.tailA.holAt table.cozy e),
    plate, gradTS_add (table.initialA.holAt table.cozy e) (iris_flat.holAt table.cozy e),
    add_assoc, add_sub_cancel_left]
  exact (((iris_fringe.grad cozy_daylight).price e.crown).mono
    (show polish ≤ 2 * S - 0 by price [])).add
    (((a.tailA.grad table.cozy).price e).mono (show polish ≤ reserve - W by price []))

theorem booth_pt (e : table.Hole z) : BoothPoint B z :=
  ⟨e.crown, a.generator.hol a.toRegion e.east⟩

theorem solves (e : table.Hole z) :
    OpticK.root (Aurora.round z.loc) (z.2.2 + (gradTS (writeA B) z).2.1) + (gradTS (writeA B) z).1
    =writeH J (z.castTo (writeA B)) := by
  have p := a.booth_pt e
  rw [p.cast, p.clock, a.bilge.quiet e.east ⟨rfl, rfl, rfl⟩, add_zero,
    p.energy (a.yard ((a.generator.pilot a.toRegion).mem e.east)),
      sub_eq_zero.mp (a.equation _ e.east)]
  rfl

theorem h_ribbon : Ribbon table.deep shifts 0 (writeH J) where
  toFringe := by
    rw [pad_stageD]
    exact ((Fringe.const nu_exact.price).mul
      (a.target.target.fringe a.toRegion ((lifts_model a.toRegion).add a.target.lift))).mono
        (by price [])
  law {m} _ := ((show m.Law _ _ model from fun _ _ _ => model_act ..).add (a.target_motion m)).smul
    nu

omit [ElemTheory] in
theorem outline : Outline (writeH J) := by
  refine ⟨nu * spin ^ 2 * 7 / 144, -nu * spin / 3, nu * spin ^ 2 * 15 / 144, ?_, ?_, ?_, ?_⟩
  · zprice [nu_exact]
  · zprice [nu_exact]
  · zprice [nu_exact]
  intro z h
  convert (nu_exact.price.mul (a.target.keen.price a.toRegion h)).mono
    (show dust ≤ 0 + reserve by price []) using 1
  unfold writeH goal model drag spinUp turnTerm
  rw [← neg_neg (pφ z), ← h.crown.c_mul, show initialQ z = nu * normalQ z from rfl]
  karith

theorem noTilt (e : z ∈ stageD) : NoTilt (writeH J) z.foot := by
  let L : FieldK := fun z => writeH J z - nu * J z - initialQ z
  have l : Level L := by
    have E y : L y = nu * (y.I + drag y + spinUp y) := by
      unfold L writeH goal model; rw [show initialQ y = nu * normalQ y from rfl]; karith
    intro y; rw [E, E]; rfl
  have v := foot_stage e
  have q := a.crown _ v
  have H (d) (h : difZ J z.foot d = 0) (k : difZ L z.foot d = 0) :
    difZ (writeH J) z.foot d = 0 := by
    have w := a.h_ribbon.holAt table.cozy v
    have t := a.target.hol a.toRegion v
    unfold L at k
    rw [(((w.hasDifZ d).sub ((HasDifZ.const _).mul (t.hasDifZ d))).sub
      ((holAt_initialQ q).hasDifZ d)).difZ,
      h, difZ_initialQ_foot q rfl] at k
    simpa using k
  have f := a.foot _ e
  have g := l.noTilt z.foot
  exact ⟨H _ f.radial g.radial, H _ f.vertical g.vertical⟩

theorem work : Work (writeA B) (writeH J) where
  a := a.gen_ribbon
  gradient _ := a.gradient
  h := a.h_ribbon
  outline := a.outline
  foot _ := a.noTilt
  invariant z e θ φ := by
    have c := a.crown _ (foot_stage e)
    unfold writeH goal model spinUp normalQ
    rw [c.I_rotor, c.c_rotor, a.invariant _ e]; rfl
  equation _ e := sub_eq_zero.mpr (a.solves e)

end Spy

end

/-! ### Iteration -/

section

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Aurora OpticK

open Tor.Station Tor.Bowl
variable [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]
  [ArcTheory] [ElemTheory]
variable {z : TS K}

abbrev Stock := Ribbon table.deep Set.univ (2 * H)

variable {p q : ℝ} {b : Bool} {σ : K} {F G : FieldK}
namespace Keen
open scoped Orb.Rule
section

omit [ElemTheory]

theorem add (h : Keen stageD b p F) (j : Keen stageD b p G) :
    Keen stageD b p (fun z => F z + G z) :=
  fun _ t _ e a => (h t e a).add (j t e a)

theorem sub (h : Keen stageD b p F) (j : Keen stageD b p G) :
    Keen stageD b p (fun z => F z - G z) :=
  fun _ t _ e a => (h t e a).sub (j t e a)

theorem mul (h : Keen stageD b p F) (j : Keen stageD b q G) :
    Keen stageD b (p + q) (fun z => F z * G z) :=
  fun _ t _ e a => (h t e a).mul (j t e a)
end

theorem agree (h : Keen stageD b p F) (r : EqOn F G stageD) : Keen stageD b p G :=
  fun _ t _ e a => (h t e a).congr (fun _ i => r (vista.along e a i))

open Filter in
theorem close (h : ∀ r, ∃ G, Keen stageD b p G ∧ ∀ z ∈ stageD, Price r (G z - F z)) :
    Keen stageD b p F := by
  choose U a w using h
  intro k t x e u
  refine Swing.limit (L := atTop) (Eventually.of_forall (fun n => a n t e u)) ?_
  intro i v r
  filter_upwards [eventually_ge_atTop r] with l g
  exact (w l _ (vista.along e u v)).mono g

omit [ElemTheory] in
theorem base (h : Keen stageD b p F) : Keen stageD b p (TS.base F) :=
  fun _ t _ e a => h t (foot_stage e) a.foot

theorem slot (s : Price 0 σ) : Keen stageD b S (TS.slot σ) := by
  intro k t x e a
  unfold TS.slot alt
  swing [s, a.I, a.crown.I_exact, a.normal, a.radial_shift]

theorem normal (h : Keen stageD b p F) (s : Price 0 σ) :
    Keen stageD b (p - W) (TS.normal σ F) := by
  intro k t x e a
  have g : Swing k 0 (fun i => (x i).direction σ) := by
    unfold direction TS.«radial» vertical; swing [s, a.I, price_ex 1, price_ep 1]
  exact ((h.air vista.toRegion t (foot_stage e) a.foot).dif g).mono (by price [])

theorem jet (h : Keen stageD b p F) :
    Keen stageD b (p + S - W) (TS.jet F) := by
  have c (μ : K) (s : Price 0 μ) :=
    ((slot s).mul (h.normal s)).mono (show p + S - W ≤ _ by price [])
  apply (((h.base.mono (by price [])).add (c 1 .one)).add (c (-1) Price.one.neg)).agree
  intro z e
  exact ((vista.crown _ e).jet ((h.hol vista.toRegion (foot_stage e)).at_disc mem_disc_self)).symm

theorem conv [IntegrationTheory] [GenericTheory] (h : Keen stageD b p F) (g : Fringe table.long q F)
    {K0 : K → K} (m : Mild K0) : Keen stageD b p (Axis.round.conv K0 F) := by
  intro k t x e a
  refine Swing.integral ?_ ?_ circle_mass
  · intro θ w
    exact ((Swing.const (m.price _ w)).mul (h t (x := fun i => (x i).rotor θ 0)
      (Booth.Thick.rotor e θ 0) (a.rotor θ 0))).mono (by price [])
  · intro i w
    exact m.lift.mul ((table.track g .round (toLong (vista.along e a w))).lift.mono (subset_univ _))

end Keen

namespace Stock

variable (h : Stock F)
include h

omit [ElemTheory] in
theorem fit : Fast.Fit table (2 * H) F := Fast.fit_ribbon h trivial

theorem mild : Keen stageD false (2 * H) F := by
  apply Keen.mild _ vista.toRegion; rw [← pad_stageD]; exact h.toFringe

variable [IntegrationTheory]

theorem motion (m : Motion) : m.Law table.long.s (m.l * m.e) (Fast.B F) :=
  h.fit.B_law (h.law trivial)

theorem bilge : Bilge (Fast.B F) :=
  fun m => (h.motion m).mono (fun _ => toLong)

theorem motion_c (m : Motion) : m.Law stageD m.l (Fast.C F) :=
  h.fit.C_law (h.law trivial)

variable [GenericTheory]

theorem fringe : Fringe table.long reserve (Fast.B F) :=
  h.fit.B_ok.mono (show reserve ≤ 2 * H + S - W by price [])

section
variable (k : Keen stageD b (2 * H) F)
include k

theorem generator : Glint stageD b (Fast.B F) where
  lift := h.fringe.lift.mono (fun _ => toLong)
  keen := by
    have c (μ : K) (s : Price 0 μ) (e : μ ^ 2 = 1) : Keen stageD b reserve (Fast.part μ F) :=
      ((Keen.slot s).mul ((k.normal s).conv (h.fit.normal e) (mild_wave e))).mono (by price [])
    exact (((k.base.conv h.fit.base mild_primitive).mono (by price [])).add
      (c 1 .one (one_pow _))).add (c (-1) Price.one.neg (by simp))

theorem target : Glint stageD b (Fast.C F) where
  lift := h.fit.C_ok.lift
  keen := ((k.mono (by price [])).sub (k.jet.mono (by price []))).add
    ((k.base.conv h.fit.base mild_avg).mono (by price []))
end

theorem cancel (e : z ∈ stageD) : F z + advection (Fast.B F) z = Fast.C F z := by
  have a := h.fringe.holAt table.cozy (toLong e)
  rw [← h.fit.solved (toLong e), TS.«swing», a.difZ_dir_add,
    a.difZ_dir_add, a.difZ_dir_smul, a.difZ_dir_smul]
  rw [show difZ _ z TS.«radial»=radial (gradTS (Fast.B F) z) from rfl,
    show difZ _ z vertical = pr₁ (gradTS (Fast.B F) z) from rfl]
  unfold advection lurch alt
  simp only [smul_eq_mul]
  karith

theorem invariant (e : z ∈ stageD) (θ φ : K) : Fast.C F (z.foot.rotor θ φ) = Fast.C F z.foot := by
  have d := Booth.Thick.rotor (foot_stage e) θ 0
  rw [← zero_add φ, rotor_lon,
    shift_law.mp (h.motion_c (Motion.shift 0 φ)) d (drift_stage d (slide_drift ..)),
    ← rotor_foot, Fast.C_foot, Fast.C_foot]
  exact h.fit.gamma_invariant (toLong e) θ

theorem arc_grad (j : Stock G) (e : z ∈ stageD) : Arc (fun i => gradTS (Fast.B (F + i • G)) z) := by
  apply (Arc.line (gradTS (Fast.B F) z) (gradTS (Fast.B G) z)).congr
  intro i _; dsimp only
  have a : HolAt (i • Fast.B G) z := (HolAt.const _).smul (j.fringe.holAt table.cozy (toLong e))
  rw [← gradTS_smul, ← gradTS_add (h.fringe.holAt table.cozy (toLong e)) a]
  symm
  apply grad_congr
  filter_upwards [vista.wide.near e] with _ u
  exact h.fit.B_line j.fit i (toLong u)

end Stock

def loop (F : FieldK) (z : TS K) : K := F z + residual (Fast.B F) (Fast.C F) z

variable [IntegrationTheory] [GenericTheory] [Silo.Warden.LowTheory]

namespace Stock
variable (h : Stock F)
include h

theorem arc_loop (j : Stock G) (e : z ∈ stageD) : Arc (fun i => loop (F + i • G) z) := by
  refine (Arc.line _ _).add
    (arc_residual vista e ?_ (h.arc_grad j e) ?_ (h.target h.mild) (j.target j.mild))
  · intro i u
    have a : Stock (F + i • G) := h.line j (High.price u)
    exact a.generator a.mild
  · exact fun i _ _ u => h.fit.C_line j.fit i (toLong u)

theorem gain (k : Keen stageD b (2 * H) F) :
    Keen stageD b reward (fun z => loop F z - bill z) := by
  apply (advection_error (h.generator k) vista h.bilge.hush (h.target k)).agree
  intro z e; dsimp only [loop]
  rw [← h.cancel e]
  karith

theorem next (k : Keen stageD b (2 * H) F) : Keen stageD b (2 * H) (loop F) := by
  simpa using ((h.gain k).mono (by price [])).add (vista.keen_bill b)

theorem looping : Stock (loop F) where
  toFringe := by
    rw [pad_stageD]
    exact (h.next h.mild).fringe vista.toRegion (h.lift.add (lifts_residual (h.generator h.mild)
      (h.target h.mild) vista.toRegion (lifts_nilK vista)))
  law {m} e := (h.law e).add (residual_law m vista (h.generator h.mild) (h.bilge m) (h.motion_c m))

end Stock

theorem spy_exists : ∃ B J, Spy B J := by
  obtain ⟨F, h, k, f⟩ := Ribbon.picard_extra (P := table.deep) (o := Set.univ) loop bill
    (show 2 * H < reward by price [])
    (fun _ (h : Stock _) _ e => (h.gain h.mild).price vista.toRegion e)
    (fun _ _ h j _ => Stock.arc_loop h j)
    (Keen stageD true (2 * H))
    (fun _ _ _ _ _ => .zero)
    (fun _ (h : Stock _) k => ⟨h.looping, h.next k⟩)
    (fun _ _ c => Keen.close (fun r => let ⟨_, _, v, w⟩ := c r; ⟨_, v, w⟩))
  change Stock F at h
  exact ⟨_, _, {
    toVista := vista
    generator := h.generator k
    target := h.target k
    equation := fun _ e => add_eq_left.mp (f e)
    bowsprit := h.fringe
    straight := Fast.straight_B _
    motion := h.motion
    target_motion := h.motion_c
    foot := fun _ e => h.fit.C_noTilt (foot_stage e) rfl
    invariant := fun _ => h.invariant
  }⟩

end
/-! ### Inlay and sharp estimates -/

section
open ZoomCalc Set
open scoped FastAdd Rapid Slots Matrix
open Tor TS Tor.Station Chart
variable [Request] [Design] [Block] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]
  [ArcTheory] [ElemTheory]

abbrev chartD := Set.ofPred (Aria.booth.Deep (-5))

structure Observatory [Chart] (B J : FieldK) : Prop where
  spy : Spy B J
  display : SetIn (writeA B) (writeH J)

/-- Records the stationary normalization came from the loop. -/
class Registered [Chart] : Prop where
  find : ∃ B J, Observatory B J

section
variable [Silo.Warden.LowTheory] [GenericTheory] [IntegrationTheory] [Inlay]

theorem chart_exists : ∃ _ : Chart, Registered := by
  obtain ⟨_, _, a⟩ := spy_exists
  obtain ⟨_, e⟩ := Inlay.embed a.work
  exact ⟨_, ⟨_, _, a, e⟩⟩

@[instance_reducible] def chart : Chart := chart_exists.choose

theorem chart_registered : @Registered _ _ _ _ _ _ _ _ chart := chart_exists.choose_spec

end

omit [ElemTheory] in
theorem chart_stage : chartD ⊆ stageD := fun _ e => Booth.Thick.mono e
    (show (-6 : K) ≤ -5 by karith)

theorem chart_vista : Vista chartD where
  crown z e := vista.crown z (chart_stage e)
  rad z e := vista.rad z (chart_stage e)
  normal z e := vista.normal z (chart_stage e)
  yard _ e := vista.yard (chart_stage e)
  thick _ e _ h := Booth.Thick.near (Aria.look (by rw [abs_le]; constructor<;>karith)) e
    (mem_disc.mp h)

variable {p : ℝ} {x : K}

omit [Aurora] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem circuit_of_pitch (d : Depth p x) (u : Fog 0.057 (pitch x)) : Circuit chartD p x := by
  have h : hub x ∈ chartD := by
    refine ⟨d.center, .of_le ?_, .of_le ?_, ?_, .of_le ?_, .of_le ?_⟩
    · change _ ≤ -(-1 : K); karith
    · change -(-1 : K) ≤ _; karith
    · rw [hub_c]; exact (Fog.of_le (by karith)).trans u
    · change |(3 - 3) / _| ≤ _
      rw [sub_self, zero_div, abs_zero, Booth.Span.rad]; karith
    · unfold Booth.pSlot
      rw [show pr₁ (hub x) = 0 from rfl]; simp; karith
  exact ⟨d, fun θ => Booth.Thick.rotor h θ 0⟩

variable [Chart] {B J : FieldK} {z : TS K}

namespace Observatory

variable (a : Observatory B J)
include a

omit [ElemTheory] in
theorem scale : pact.scale = spin := by
  rw [a.display.booth]; exact Aria.Sound.scale_eq

omit [ElemTheory] in
theorem tempo : pact.Tempo where
  freq x := ⟨_, a.display.cargo.freq.hol x⟩
  loft z := ⟨_, a.display.cargo.loft.hol z⟩

theorem sextant : Sextant chartD B J pact.toBooth where
  toVista := chart_vista
  generator := ⟨fun _ t _ e => a.spy.generator.keen t (chart_stage e),
    a.spy.generator.lift.mono chart_stage⟩
  target := ⟨fun _ t _ e => a.spy.target.keen t (chart_stage e), a.spy.target.lift.mono chart_stage⟩
  equation _ e := a.spy.equation _ (chart_stage e)
  quiet _ e _ h := a.spy.bilge.drift (chart_stage e) h
  readout z e u t := by
    have f := (a.display.fixed (t - z.1) 0).freq (z.1, z.c)
    simp at f
    rw [f, a.display.freq _ e, u]; rfl
  register := a.tempo.freq

theorem motor (e : z ∈ chartD) (f : z.foot = z) :
    nu • ham (goal J) z = pact.orbit z - tick := by
  rw [← a.tempo.orbit (chart_vista.crown _ e) f, add_sub_cancel_left]
  have g : pact.H =ᶠ[nhdsZ z] nu • goal J := by
    filter_upwards [chart_vista.wide.near e] with _ h using a.display.h _ h
  unfold ham
  rw [grad_congr g, gradTS_smul]
  simp

theorem windlass : Windlass chartD B J pact.toBooth where
  toSextant := a.sextant
  motor z e f := by
    rw [← inv_smul_smul₀ nu_pos.ne' (ham _ _), a.motor e f, Booth.orbit,
      add_assoc, add_sub_cancel_left, smul_add, smul_smul, stroke,
        div_eq_inv_mul, add_sub_cancel_left]
    rw [show Z = ex 0 by exact TS.same rfl rfl rfl rfl rfl rfl rfl]
    constructor <;> simp [ex]
  still z e d h := by
    rw [h.eq_slide, ← Motion.act_shift, ← Motion.act_shift]
    apply ship_act _ vista.toRegion a.spy.generator (a.spy.bilge _) _ (chart_stage e)
    intro y v
    rw [Motion.act_shift]; exact drift_stage v (slide_drift ..)

variable [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory]

theorem yaw {t c : K} (l : Fog 0.057 c) (u : c ≤ 1) (d : Depth p (swellKey c)) :
    ExactPrice (yawPrice p) (pact.yawRate (t, c)) ∧ 0.002 * spin ≤ pact.yawRate (t, c) := by
  have e := pitch_cover (by karith [l.rough]) u
  rw [← e]
  exact a.sextant.yaw (circuit_of_pitch d (by rwa [e])) _

theorem lock : {P : Set (TS K)} → P ⊆ chartD →
    (slow longRate P).pad.Locked S (fun z => pact.yawRate (z.1, z.c)) := by
  intro P e g h
  have q := chart_vista.crown _ (e h.zero)
  obtain ⟨p, d⟩ := key_depth q.c_exact
  refine ⟨yawPrice p, min_le_left .., fun i u => ?_⟩
  have v : Aria.booth.Deep (-5) (g i) := e (h.maps u)
  have s : Sky (slow longRate P).pad W (fun z => z) :=
    Fee.id.sky Tor.width_pos.le (fun _ k => table.well _ (chart_stage (e k)))
  have lo : Fog 0.057 (g i).c := (Fog.of_le (by karith)).trans v.c
  exact (a.yaw lo v.crown.c_le (key_near q v.crown
    ((s.u.change h u).mono Tor.spin_width)
    ((s.v.change h u).mono Tor.spin_width) d)).1

theorem sharp : Sharp pact.toBooth where
  positive x h := by
    obtain ⟨p, d⟩ := key_depth
      (show ExactPrice 0 x.2 by zprice +sign [show 0.01 ≤ x.2 by karith [h.1], h.2])
    rw [a.scale]; exact (a.yaw (Fog.of_le (by karith [h.1])) h.2 d).2
  precession := by
    rintro ⟨t, c⟩ ⟨(l : _ ≤ c), (u : c ≤ _)⟩
    have e := pitch_cover (c := c) (by karith [l]) (by karith [u])
    rw [a.scale, ← e]
    exact a.sextant.precession
      (circuit_of_pitch (key_coast ⟨l, u⟩) (by rw [e]; exact Fog.of_le (by karith [l]))) _ rfl
  twist := by
    rintro ⟨t, c⟩ ⟨(l : _ ≤ c), (u : c ≤ _)⟩
    have e := pitch_cover (c := c) (by karith [l]) (by karith [u])
    rw [a.scale, ← e]
    exact a.sextant.twist
      (circuit_of_pitch (key_coast ⟨l, u⟩) (by rw [e]; exact Fog.of_le (by karith [l]))) _ rfl
  lock := a.lock (by
    intro z h
    have k : z ∈ Aria.booth.Far (-4) := by rw [a.display.booth] at h; exact h
    exact (Booth.of_far Aria.scale_pos (by rw [abs_le]; constructor<;>karith) k).mono (by karith))

end Observatory

theorem chart_ok [Registered] [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory] :
    Chart.OK :=
  let ⟨_, _, a⟩ := Registered.find
  a.display.ok a.sharp

end

scoped [OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Orb.chart SmoothBranching.ADS.Ext.G.Orb.chart_registered SmoothBranching.ADS.Ext.G.Orb.chart_ok

/-!
## Sight: Sight of the stationary photon manifold

Putting together estimates for the radial projection of the
stationary photon region.

* `Ticket`: a normalization, stationary or not, used in a window
  (`office`) suitable for studying the encounter gap later.
* `Rail`: latitude and radial momentum zero. Such points are
  fixed by appropriate reversal. Thus projecting a target phase
  point of this kind leaves angular positions fixed (stationary
  project). The stationary radial shift in the projection is
  independent of the mixed radius.
* Motion laws for registered stationary charts, and close estimates
  on radius including tangential derivatives and acceleration.
* Description of the radial shift (`keel`) on the rail; the tilt
  estimate we need even to separate ± encounters.
* Proof of sharp fold inequality, expressing the radial window
  on the rail via a loop through different coordinate systems.
-/

open ZoomCalc Set
open scoped FastAdd

open scoped Rapid Slots Matrix
open Tor TS Chart

variable [Request] [Design] [Block]

abbrev page : Note := ⟨-1, longRate, by rw [abs_le]; constructor<;>karith, le_rfl, long_echo⟩

def flicker : Motion := ⟨1, -1, 0, 0, 1, by simp, by simp, one_pos⟩

def reverse(z : TS K) : Motion := ⟨-1, -1, 2 * z.1, 2 * z.2.1 0, 1, by simp, by simp, one_pos⟩

/-- Space-time event at the equator with pᵣ=0.
Fixed by reversal of all the angles (including time),
but not by the latitude flip alone. -/
structure Rail (z : TS K) : Prop where
  equator : lat z = 0
  flat : pr₁ z = 0

variable {z : TS K}

theorem Rail.fixed (r : Rail z) : (reverse z).act z = z := by
  apply TS.same
  all_goals simp only [Motion.t_act, Motion.φ_act, Motion.r_act, Motion.y_act,
    Motion.pφ_act, Motion.pr_act, Motion.py_act, r.equator, r.flat, reverse]
  all_goals karith

theorem from_fixed {w : TS K} (e : w = (reverse z).act w) : Rail w ∧ lon w = lon z := by
  have y : lat w = -1 * lat w := (congrArg (fun v => lat v) e).trans ((reverse z).y_act _)
  have r : pr₁ w = 1 * -1 * pr₁ w := (congrArg (fun v => pr₁ v) e).trans ((reverse z).pr_act _)
  have l : lon w = -1 * lon w + 2 * lon z := congrArg (fun v => lon v) e
  exact ⟨⟨by karith [y], by karith [r]⟩, by karith [l]⟩

theorem Rail.foot (r : Rail z) : Rail z.foot := ⟨r.equator, rfl⟩

variable [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]

abbrev office := page.desk

theorem to_stage {m j} (h : office.At m j z) : Station.table.At m j z :=
  h.mono (show -6 ≤ (-1 : K) by karith)

theorem to_chart (h : office.Deep z) : z ∈ chartD := h.mono (show -5 ≤ (-1 : K) by karith)

theorem to_flat {m} (h : office.At m .short z) : office.Flat z := h.flat office.look

omit [ArcTheory] in
theorem acted {m : Motion} (l : m.l = 1) {e i j} (h : Aria.booth.Thick e i j z) :
    Aria.booth.Thick e i j (m.act z) := act_thick m h h (by rw [m.pφ_act, l, one_mul])

theorem latFlip {i j} (h : office.At i j z) : office.At i j (flicker.act z) := acted rfl h

variable [ElemTheory]

structure Ticket (g : KV 4 → KMat 4 4) (e l : K) (b : Testament K)
    (π : Shift) : Prop extends View page g e l b π where
  aisle : Room (e + 1) (-1)

namespace Ticket
variable {g e l b π} (t : Ticket g e l b π)
include t

omit [Aurora.Sound] [ArcTheory] [ElemTheory] in
theorem scale : b.scale = spin := by rw [t.setup.eq]; exact Aria.Sound.scale_eq

omit [ElemTheory] in
theorem far_deep (h : z ∈ b.Far (-1)) : office.Deep z := by
  rw [t.setup.far] at h
  exact Booth.of_far Aria.scale_pos page.aperture h

omit [ElemTheory] in
theorem wide_flat (h : z ∈ b.Wide (-1)) : office.Flat z := by
  rw [t.setup.wide] at h
  exact Booth.of_wide Aria.scale_pos page.aperture h

theorem seat (h : office.Deep z) : π z = project b.A z := t.proj_eq h t.aisle

theorem right (h : office.Deep z) : (π z).castTo b.A = z := by rw [t.seat h, t.script.right h]

theorem land (h : office.Deep z) : office.Hole (π z) := by rw [t.seat h]; exact t.script.land h

theorem flat (h : office.Deep z) : office.Flat (π z) := to_flat (t.land h)

theorem ticket_time (h : office.Deep z) : (π z).1 = z.1 := by rw [t.seat h, t.script.proj_t h]

theorem p (h : office.Deep z) : (π z).2.2 = z.2.2 := congrArg (fun x => x.2.2) (t.right h)

theorem rail_map : office.deep.Map office.hole π := t.script.proj.congr (fun _ h => (t.seat h).symm)

end Ticket

def staff (z : TS K) : K := (radial z - 3 + Aria.booth.boost (lat z)) * spin⁻¹

omit [ElemTheory] in
theorem staff_fringe : Fringe office.hole 0 staff :=
  ((office.r.add (office.look.fringe.comp (office.fee.y.map (fun _ h => Booth.Thick.strip h)))).mul
    (.const (show Price (-S) spin⁻¹ by zprice []))).mono (show 0 ≤ S + -S by price [])

namespace Ticket
variable {g e l b π} (t : Ticket g e l b π)
include t

omit [ArcTheory] [Aurora.Sound] [ElemTheory] in
theorem reach_staff : b.reach π = fun z => staff (π z) := by
  funext; unfold Booth.reach staff
  rw [t.scale, t.setup.boost, div_eq_mul_inv]; karith

theorem reach : Fringe office.deep 0 (b.reach π) := by
  rw [t.reach_staff]; exact staff_fringe.comp t.rail_map

theorem span (h : office.Deep z) :
    spin * b.reach π z = radial z - 3 - (gradTS b.A (π z)).2.2 1 + Aria.booth.boost
      (lat (π z)) := by
  have a : radial (π z) + (gradTS b.A (π z)).2.2 1 = radial z :=
    congrArg (fun w => radial w) (t.right h)
  rw [t.reach_staff]; dsimp only [staff]
  rw [mul_left_comm, mul_inv_cancel₀ Tor.spin_pos.ne']; karith [a]

theorem stroke (h : office.Deep z) : ExactPrice 0 (Orb.stroke b.toBooth z) := by
  unfold Orb.stroke; zprice [nu_exact, t.rate.price h]

theorem rate0 : Fringe office.deep 0 (fun z => b.roundRate (z.1, z.c)) := by
  simpa using (t.rate.mono (by price [])).add (.const nu_exact.price)

omit t in
theorem U_ok : Fringe office.deep 0 U :=
  (office.I.fringe.ham office.cozy).reprice (fun _ h => price_U (office.crown h))

omit t [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem Z_ok : Price 0 (Z : TS K) := by
  rw [show Z = ex 0 by exact TS.same rfl rfl rfl rfl rfl rfl rfl]
  exact price_ex _

theorem orbit : Fringe office.deep 0 b.orbit :=
  ((Fringe.const price_tick).add ((t.rate0.smul U_ok).mono (by price []))).add
    ((t.spin.smul (.const Z_ok)).mono (by price []))

theorem speed : Fringe office.deep (-W) (b.speed π) :=
  (t.reach.diff_var office.cozy t.orbit).mono (show -W ≤ 0 + 0 - W by price [])

end Ticket

variable [Chart]

abbrev riseOld := pact.reach Chart.proj

abbrev speedOld := pact.speed Chart.proj

omit [Aurora.Sound] [Aria.Sound] [ArcTheory] [ElemTheory] in
theorem past [OK] : Ticket Aurora.round (-4) 0.002 pact Chart.proj :=
  ⟨old (room (show (-4 : K) + _ ≤ -1 by karith)), room (by karith)⟩

variable {B J : FieldK} (a : Observatory B J)

namespace Observatory

include a

omit [ElemTheory] in
theorem flat_eq (h : office.Flat z) : pact.A z = writeA B z := a.display.a _
    (h.mono (show -5 ≤ (-1 : K) by karith))

theorem flat_germ (h : office.Flat z) : pact.A =ᶠ[nhdsZ z] writeA B := by
  filter_upwards [office.cozy.around h] with _ e using a.flat_eq e

theorem slopes (h : office.Flat z) : gradTS pact.A z = gradTS
    (writeA B) z := grad_congr (a.flat_germ h)

theorem span_same {w : TS K} (h : office.Flat z) (g : office.Flat w) (e : z.foot = w.foot) :
    pr₁ (gradTS pact.A z) = pr₁ (gradTS pact.A w) := by
  rw [a.slopes h, a.slopes g]
  have t := (writeA_straight a.spy.straight).level 0 1
  rw [hop, zero_smul, one_smul, zero_add] at t
  change difZ _ z vertical = difZ _ w vertical
  rw [← show difZ _ z.foot vertical = difZ _ z vertical from t z, e]
  exact t w

end Observatory

section
variable [Registered]

theorem same_span {w : TS K} (h : office.Flat z) (g : office.Flat w) (e : z.foot = w.foot) :
    pr₁ (gradTS pact.A z) = pr₁ (gradTS pact.A w) := let ⟨_, _, u⟩ :=
      Registered.find; u.span_same h g e

theorem pact_law (m : Motion) : m.Law office.flat.s (m.l * m.e) pact.A := by
  obtain ⟨_, _, u⟩ := Registered.find
  exact ((u.spy.writeA_motion m).mono (fun _ => to_stage)).congr (fun _ e => (u.flat_eq e).symm)

omit [ElemTheory] in
theorem target_law (m : Motion) : m.Law office.deep.s m.l pact.H := by
  obtain ⟨_, j, u⟩ := Registered.find
  have c : m.Law stageD m.l model := fun _ _ _ => model_act ..
  exact (((c.add (u.spy.target_motion m)).smul nu).mono (fun _ => to_stage)).congr
    (fun _ e => (u.display.h _ (to_chart e)).symm)

variable [OK]

theorem flat_link (m : Motion) (e : office.Flat z) (g : office.Flat (m.act z)) :
    m.Link (m.l * m.e) pact.A pact.A z := past.script.fringe.link office.cozy (pact_law m) e g

theorem deep_link (m : Motion) (e : office.Deep z) (g : office.Deep (m.act z)) :
    m.Link m.l pact.H pact.H z := past.target.link office.cozy (target_law m) e g

theorem old_proj_act (m : Motion) (e : office.Deep z) (g : office.Deep (m.act z)) :
    Chart.proj (m.act z) = m.act (Chart.proj z) := by
  rw [past.seat g, past.seat e, past.script.proj_act ((pact_law m).mono (fun _ => to_flat)) e g]

theorem flat_angles (e : office.Flat z) (r : Rail z) :
    pφ (gradTS pact.A z) = 0 ∧ py (gradTS pact.A z) = 0 := by
  have h := flat_link (reverse z) e (by rwa [r.fixed])
  have u := h.grad_p 0
  have v := h.grad_p 2
  rw [r.fixed] at u v
  change _ = -1 * _ at u v
  exact ⟨by karith [u], by karith [v]⟩

theorem old_proj_rail (e : office.Deep z) (r : Rail z) : Rail
    (Chart.proj z) ∧ lon (Chart.proj z) = lon z := by
  have t := old_proj_act (reverse z) e (by rwa [r.fixed])
  rw [r.fixed] at t
  exact from_fixed t

theorem rail_old_proj (e : office.Deep z) (f : z.foot = z)
    (y : lat (Chart.proj z) = 0) : Rail z := by
  have p : pr₁ z = 0 := by rw [← f]; rfl
  have q : pr₁ (Chart.proj z) = 0 := by rw [past.p e, p]
  have h := congrArg (fun w => lat w) (past.right e)
  change _ + py (gradTS pact.A (Chart.proj z)) = _ at h
  rw [(flat_angles (past.flat e) ⟨y, q⟩).2, add_zero, y] at h
  exact ⟨h.symm, p⟩

theorem old_foot (e : office.Deep z) (r : Rail z) : (Chart.proj z).foot = z.foot := by
  obtain ⟨h, l⟩ := old_proj_rail e r
  apply TS.same
  · exact past.ticket_time e
  · exact l
  · rfl
  · exact h.equator.trans r.equator.symm
  · exact congrFun (past.p e) 0
  · rfl
  · exact congrFun (past.p e) 2

theorem rail_reach (e : office.Flat z) (r : Rail z) :
    spin * riseOld z.foot = -pr₁ (gradTS pact.A z) + Aria.booth.boost 0 := by
  have h : office.Deep z.foot := e.lower page.aperture _
  rw [past.span h, (old_proj_rail h r.foot).1.equator,
    same_span (past.flat h) e (old_foot h r.foot), show radial z.foot = 3 from rfl]
  karith

theorem law_reach (m : Motion) : m.Law office.deep.s 1 riseOld := by
  intro z e g
  unfold riseOld; rw [one_mul, past.reach_staff]; dsimp only [staff]
  rw [Aria.Sound.boost_eq _ (strip_two (past.flat g).strip),
    Aria.Sound.boost_eq _ (strip_two (past.flat e).strip),
    old_proj_act m e g, m.r_act, m.y_act]
  rcases m.d_or with h|h <;> simp [h, Aurora.Sound.boost_even]

theorem orbit_act (m : Motion) (e : office.Deep z) (g : office.Deep (m.act z)) (f : z.foot = z) :
    pact.orbit (m.act z) = m.e • m.lin (pact.orbit z) := by
  rw [← past.tempo.orbit e.crown f, ← past.tempo.orbit g.crown (by rw [m.foot_act, f]),
    m.lin_add, m.lin_tick, smul_add, smul_smul, ← sq, m.e_sq, one_smul, (deep_link m e g).ham]

theorem stop (e : office.Deep z) (f : z.foot = z) (r : Rail z) : speedOld z = 0 := by
  let m := reverse z
  have j : m.act z = z := r.fixed
  have g : office.Deep (m.act z) := by rwa [j]
  have u : m.Link 1 riseOld riseOld z := past.reach.link office.cozy (law_reach m) e g
  have s : difZ riseOld (m.act z) (pact.orbit (m.act z)) = -difZ riseOld z (pact.orbit z) := by
    rw [orbit_act m e g f, u.right.difZ_dir_smul, u.slope, one_mul,
      show m.e = -1 from rfl, neg_one_smul]
  rw [j] at s
  exact eq_zero_of_neg_eq s.symm

end

variable [OK]

namespace Observatory
include a

theorem descend (e : office.Deep z) : Aria.booth.east (Chart.proj z) = castBack B z := by
  have h := past.land e
  have k := past.right e
  have eq : (Chart.proj z).castTo (writeA B) = z := by
    unfold TS.castTo; rw [← a.slopes (past.flat e)]; exact k
  rw [(a.spy.booth_pt (to_stage h)).cast] at eq
  exact ((congrArg (castBack B) eq.symm).trans
    ((a.spy.generator.glass vista.toRegion).left (to_stage h.east))).symm

theorem loc (e : office.Deep z) : (ship B z).loc = Aurora.port (Chart.proj z).loc := by
  rw [ship, emitFrom, BoothPoint.loc_send, ← a.descend e, BoothPoint.loc_east (past.flat e).strip]

theorem reach_eq (e : office.Deep z) :
    riseOld z = z.c + ((radial z - 3) + dent B z) / spin := by
  have g : radial (ship B z) = radial (Chart.proj z) + Aurora.boost
    (lat (Chart.proj z)) := congrFun (a.loc e) 2
  unfold riseOld Booth.reach dent
  rw [past.setup.boost, past.scale, Aria.Sound.boost_eq _ (strip_two (past.flat e).strip), ← g]
  have p := Tor.spin_pos
  change 0 < spin at p
  field_simp; karith

theorem reach_diff (e : office.Deep z) (v : TS K) (p : radial v = 0) :
    difZ riseOld z v = difZ TS.c z v + difZ (dent B) z v *spin⁻¹ := by
  have d := (a.spy.hol_dent (to_stage e)).hasDifZ v
  have r := (HasDifZ.id (x := z) (v := v)).snd.fst.apply 1
  have g := ((e.crown.holAt_c.hasDifZ v).add
    ((((r.sub (.const 3)).add d)).mul (.const spin⁻¹))).difZ
  simp only [p, sub_self, zero_add, mul_zero, add_zero] at g
  rw [← g]
  apply difZ_congr
  filter_upwards [office.cozy.around e] with w h using (a.reach_eq h).trans (by rw [div_eq_mul_inv])

variable [Silo.Warden.LowTheory]

theorem speed_eq (e : office.Deep z) (f : z.foot = z) : speedOld z = nu * oar B z * spin⁻¹ := by
  change difZ riseOld z _ = _
  rw [a.reach_diff e _ (Windlass.tangent_orbit e.crown).1, Windlass.orbit_c e.crown,
    a.windlass.orbit_dent (to_chart e) f, zero_add]

theorem accel (e : office.Deep z) (f : z.foot = z) : Price (s 292)
    (difZ speedOld z (pact.orbit z)) := by
  let v := pact.orbit z
  have h := a.windlass.orbit_oar (to_chart e) f (past.orbit.price e)
  have d := (((past.speed.holAt office.cozy e).hasDifZ v).sub (((HasDifZ.const nu).mul
    ((a.windlass.oar_hol (to_chart e)).hasDifZ v)).mul (.const spin⁻¹))).difZ
  have t : v.Tangent := Windlass.tangent_orbit e.crown
  rw [t.dif_eq_zero f (by
    filter_upwards [office.cozy.around e] with _ g
    exact fun j => sub_eq_zero.mpr (a.speed_eq g j)), zero_mul, zero_add, mul_zero, add_zero,
    eq_comm, sub_eq_zero] at d
  rw [d]; unfold v
  zprice [h, nu_exact]

end Observatory

variable [Registered]

theorem drift_reach (e : office.Deep z) {d : TS K} (r : d.Drift) : difZ riseOld z d = 0 := by
  rw [← difZ_const (riseOld z) z d]
  apply difZ_congr_line; filter_upwards with t
  rw [(drift_scale r t).eq_slide]
  exact shift_law.mp (law_reach _) e (e.drift (slide_drift ..))

section
variable [Silo.Warden.LowTheory]

theorem rise_tangent (e : office.Deep z) (f : z.foot = z) (c : z.c ≤ 0.4) {v : TS K}
    (h : Price 0 v) (g : v.Tangent) :
    Price (s 292) (difZ riseOld z v - difZ TS.c z v) := by
  obtain ⟨_, _, o⟩ := Registered.find
  have p := o.windlass.tan_dent (to_chart e) f c (past.stroke e).low h g
  rw [o.reach_diff e _ g.1, add_sub_cancel_left]
  zprice [p]

theorem past_close_at (e : office.Deep z) (f : z.foot = z) : CloseAt pact.toBooth Chart.proj z := by
  obtain ⟨_, _, o⟩ := Registered.find
  refine ⟨?_, ?_, ?_, ?_, fun _ => o.accel e f, fun _ y => ?_⟩
  · change Price _ (riseOld z - z.c)
    rw [o.reach_eq e, add_sub_cancel_left, show radial z = 3 by rw [← f]; rfl, sub_self, zero_add]
    zprice [o.spy.keen_dent.price vista.toRegion (to_stage e)]
  · rw [drift_reach e ⟨rfl, rfl, rfl⟩]; exact .zero
  · rw [drift_reach e ⟨rfl, rfl, by funext i; fin_cases i <;> rfl⟩]; exact .zero
  · intro g v h p q
    change Price _ (difZ (fun x => pact.reach Chart.proj x - x.c) z v)
    rw [(past.reach.holAt office.cozy e).difZ_sub e.crown.holAt_c]
    exact rise_tangent e f g.2 h ⟨p, q⟩
  · change Price _ (speedOld z)
    rw [stop e f (rail_old_proj e f y)]
    exact .zero

theorem past_close : Close pact.toBooth Chart.proj :=
  fun _ h => past_close_at (past.far_deep h.1) h.2
end

/-! ### Radial shift and tilt on a rail -/

omit [Chart] [OK] [Registered] in
theorem near_page {i j} (e : office.At i j z) (v : TS K) : ∀ᶠt in nhdsZ (0 : K),
    office.At i j (z + t • v) :=
  (limZ_line z v).tendsto (office.cozy.around e)

abbrev keel : FieldK := fun z => pr₁ (gradTS pact.A z)

theorem keel_slope (e : office.Flat z) (r : Rail z) {v : TS K}
    (l : lat v = 0) (t : v.Tangent) : difZ keel z v = -spin * difZ riseOld z.foot v := by
  let g (u : TS K) := -spin * riseOld u + Aria.booth.boost 0
  have d : difZ keel z v = difZ g z.foot v := by
    apply difZ_congr_line; filter_upwards [near_page e v] with s h
    have rail : Rail (z + s • v) := by constructor<;>simp [l, r.equator, r.flat, t.2]
    have f : (z + s • v).foot = z.foot + s • v := by
      apply TS.same
      · rfl
      · rfl
      · change 3 = 3 + s * radial v; rw [t.1]; simp
      · rfl
      · rfl
      · change 0 = 0 + s * pr₁ v; rw [t.2]; simp
      · rfl
    rw [← f]; dsimp only [g, keel]; karith [rail_reach h rail]
  rw [d]; unfold g
  have a : HolAt riseOld z.foot := past.reach.holAt office.cozy (e.lower page.aperture _)
  rw [(((HasDifZ.const _).mul (a.hasDifZ v)).add (.const _)).difZ]; simp

omit [OK] in
theorem keel_flat (e : office.Flat z) : difZ keel z vertical = 0 := by
  rw [← difZ_const (keel z) z vertical]
  apply difZ_congr_line; filter_upwards [near_page e vertical] with s h
  apply same_span h e
  apply TS.same
  all_goals simp [foot, vertical, ep]

omit [Registered] in
theorem keel_hol (e : office.Flat z) : HolAt keel z :=
  (past.script.hol e).holAt_difZ_const vertical

theorem keel_cast (e : office.Flat z) :
    HasDifZ (castTo pact.A) z vertical
      (vertical + (difZ keel z (ep 0)) • Z + (difZ keel z (ep 2)) • ex 2) := by
  have h := past.script.hol e
  have d i : (difZ (gradTS pact.A) z vertical).2.2 i = difZ keel z (ep i) :=
    (((((holAt_grad h).hasDifZ vertical).snd.snd.apply i).difZ).symm.trans (h.difZ_comm _ _))
  convert hasDifZ_cast h vertical using 1
  rw [show Z = ex 0 by exact TS.same rfl rfl rfl rfl rfl rfl rfl]
  apply TS.same <;> simp [ex, d]
  exact keel_flat e

theorem keel_price [Silo.Warden.LowTheory] (e : office.Flat z) (r : Rail z) (c : z.c ≤ 0.4)
    {v : TS K} (l : lat v = 0) (t : v.Tangent) (w : Price 0 v) : Price S (difZ keel z v) := by
  rw [keel_slope e r l t]
  have f : office.Deep z.foot := e.lower page.aperture _
  zprice [rise_tangent f rfl c w t,
    show Price (0 - 0) (difZ TS.c z.foot v) from (fringe_c.diff cozy_daylight w).price f.crown]

/-! ### The fold -/

namespace Observatory
include a

omit [Registered] [OK] in
theorem vault (h : z ∈ chartD) (m : Motion) (l : m.l = 1) :
    ship B (m.act z) = m.act (ship B z) :=
  ship_act m vista.toRegion a.spy.generator (a.spy.bilge m) (fun _ => acted l) (chart_stage h)

omit [Registered] [OK] in
theorem sheer_eq {x} (h : hub x ∈ chartD) : sheer B x = radial (ship B (hub x)) - 3 := by
  have r : Rail (hub x) := ⟨rfl, rfl⟩
  have e := a.vault h (reverse (hub x)) rfl
  rw [r.fixed] at e
  unfold sheer hubDent joinRP pathP dent
  rw [(from_fixed e).1.flat, hub_c, show radial (hub x) = 3 from rfl, mul_zero, zero_div]
  karith

omit [Registered] [OK] in
theorem sheer_even {x} (h : hub x ∈ chartD) : sheer B (-x) = sheer B x := by
  have e : hub (-x) = flicker.act (hub x) := by simp [hub, Motion.act_of, flicker]
  rw [a.sheer_eq h, a.sheer_eq (by rw [e]; exact acted rfl h),
    e, a.vault h flicker rfl, flicker.r_act]

variable {t φ r x : K}

theorem raw_fold (e : office.Flat (curve t φ r 0 x)) :
    reachFrom pact.A (curve t φ r 0 x) = (3 - Aria.booth.boost 0) + sheer B x := by
  let z := curve t φ r 0 x
  have h : office.Deep z.foot := e.lower page.aperture _
  have d : hub x = z.foot + slide (-t) (-φ) := by
    apply TS.same<;>simp [hub, z, curve, slide, foot, TS.of]
  have v : office.Deep (hub x) := d.symm ▸ h.drift (slide_drift ..)
  have g : riseOld z.foot = riseOld (hub x) := by
    rw [d]; exact (shift_law.mp (law_reach _) h (h.drift (slide_drift ..))).symm
  have f := rail_reach e ⟨rfl, rfl⟩
  change spin * riseOld z.foot = _ at f
  rw [g, a.reach_eq v, show radial (hub x) = 3 from rfl, sub_self, zero_add,
    mul_add, mul_div_cancel₀ _ Tor.spin_pos.ne', dent, show radial (hub x) = 3 from rfl] at f
  rw [a.sheer_eq (to_chart v)]
  unfold reachFrom; karith [f]

variable [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory] {p : ℝ}

omit [Registered] [OK] in
theorem sheer_zero (c : Circuit chartD p x) (h : (0 : K) ∈ disc W x) :
    difZ (sheer B) 0 1 = 0 := by
  have d := ((a.windlass.sheer_hol c).at_disc h).difZ_dir_neg 1
  have e := c.near chart_vista.toRegion h
  apply eq_zero_of_neg_eq; rw [← d]
  apply difZ_congr_line
  filter_upwards [disc_mem_nhdsZ W] with y g
  simp
  have f := e.near chart_vista.toRegion g
  exact a.sheer_even (by rw [← f.start]; exact f.through _)

omit a [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] [ArcTheory]
    [ElemTheory] [Chart] [OK] [Registered]
    [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory] in
theorem slide_curve (s : K) : curve t φ r 0 x + s • ep 2 = curve t φ r 0 (x + s • 1) := by
  apply TS.same <;> simp [curve, TS.of, ep]

theorem fall_curve (c : Circuit chartD p x) (e : office.Flat (curve t φ r 0 x)) :
    dpy (reachFrom pact.A) (curve t φ r 0 x) = difZ (sheer B) x 1 := by
  have d := ((HasDifZ.const (3 - Aria.booth.boost 0)).add
    (((a.windlass.sheer_hol c).at_disc mem_disc_self).hasDifZ 1)).difZ
  rw [zero_add] at d
  rw [← d]
  change difZ _ _ (ep 2) = _
  apply difZ_congr_line
  filter_upwards [near_page e (ep 2)] with s h
  rw [slide_curve] at *
  exact a.raw_fold h

theorem fold (e : office.Flat (curve t φ r 0 x)) : Bend pact.A pact.scale (curve t φ r 0 x) := by
  have p : Price 0 x := e.crown.py_price
  obtain ⟨_, d⟩ := depth_exists p
  have lo : Fog 0.057 (pitch x) := by
    rw [← hub_c]
    exact (Fog.of_le (by rw [show office.e = -1 from rfl]; karith)).trans e.c
  have c := circuit_of_pitch d lo
  obtain ⟨g, hol, eq, h⟩ := a.windlass.falling c (a.sheer_zero c)
  rw [a.scale]
  have j := (a.fall_curve c e).trans (eq mem_disc_self)
  dsimp only at j
  refine ⟨(flat_angles e ⟨rfl, rfl⟩).2, ?_, ?_, ?_⟩
  · rw [j]
    change x * _ ≤ _ * x ^ 2
    have b : (0.05 : K) ^ 3 ≤ pitch x ^ 3 := pow_le_pow_left₀ (by karith) (by karith [lo.rough]) _
    have d : g x ≤ -spin / 300000 := by karith [h, b * Tor.spin_pos, Tor.spin_pos]
    karith [d * sq_nonneg x]
  · intro q; rw [j, show x = 0 from q, zero_mul]
  · intro q; change x = 0 at q; subst x
    have d : dpy (dpy (reachFrom pact.A)) (curve t φ r 0 0) = difZ (fun y => y * g y) 0 1 := by
      change difZ _ _ (ep 2) = _
      apply difZ_congr_line
      filter_upwards [near_page e (ep 2), disc_mem_nhdsZ W] with s y w
      rw [slide_curve] at y ⊢
      simp only [smul_eq_mul, mul_one, zero_add] at y ⊢
      exact (a.fall_curve (c.near chart_vista.toRegion w) y).trans (eq w)
    rw [d, (HasDifZ.id.mul ((hol.at_disc mem_disc_self).hasDifZ 1)).difZ]
    rw [pitch_zero] at h
    karith [h, Tor.spin_pos]

end Observatory

theorem past_bent [Silo.Warden.LowTheory] [IntegrationTheory] [GenericTheory] : Bent pact :=
  fun _ _ _ _ e => let ⟨_, _, u⟩ := Registered.find; u.fold (past.wide_flat e)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb
