module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage.Tape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageProps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Box.Construction.Orientation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageLight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# The reference catalog and delivery of caps

PRS I.D.9. This finishes the Cartesian placement for the slowly
varying capped model. The dynamic inner placement needs a catalog
of static realizations for comparison:
* poses along the main itinerary come from the Box interface;
* the poses during the taper are explicit Minkowski maps. We verify
  Cartesian time orientation via calculations with the coframe
  of the EF charts, and the two-chamber criterion.

This also provides the exact end values: prescribed Cartesian seed,
and a punctured constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Sphere Ultra
open Real (exp)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped Stage.Notation FastInstances FastInstances.Elementwise
sb_fix_matrix

open Glass Cyl

variable {o : Oar} {p : Pair} {j : Plan} {i : Bool} {θ : ℝ}
variable {x u : V 4} {g : SO}

namespace Oar

/-- Jacobian in the Minkowski chart near an axis. -/
def ice (o : Oar) (i : Bool) : Mat 4 4 :=
  spaceBlock (-Box.sign i * o.A i) (o.B i • 1)

lemma snow_eq (o : Oar) (i) : o.snow i = fun x => o.ice i *ᵥ x := by
  funext x
  rw [snow, ice, spaceBlock_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma jac_snow (o : Oar) (i x) : jacmat (o.snow i) x = o.ice i := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [jacmat_mulVec, o.snow_eq]
  exact DFunLike.congr_fun
    (o.ice i).mulVecLin.toContinuousLinearMap.hasFDerivAt.fderiv _

lemma ice_pull (o : Oar) (i) :
    pull (eta 4) (o.ice i) = spaceBlock (-(o.A i ^ 2)) ((o.B i ^ 2) • 1) := by
  rw [ice, pull, Box.eta_block, transpose_spaceBlock, Matrix.transpose_smul,
    Matrix.transpose_one, ← spaceBlock_mul, ← spaceBlock_mul, Matrix.mul_one,
    smul_mul_assoc, Matrix.one_mul, smul_smul, ← sq]
  cases i <;> simp [Box.sign, sq]

namespace Valid
variable (h : o.Valid p 0.141)
include h

omit h in
private lemma scalar {b : ℝ} (hb : 0 < b) : (b • (1 : Mat 3 3)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hb.ne'

lemma ice_det (i) : (o.ice i).det ≠ 0 := by
  rw [ice, det_spaceBlock]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Box.sign_ne i)) (h.A i).ne')
    (scalar (h.B i))

lemma snow_det (i x) : (jacmat (o.snow i) x).det ≠ 0 := by rw [jac_snow]; exact h.ice_det i

lemma ice_slice (i) : Sliced (pull (eta 4) (o.ice i)) := by
  refine ⟨lorentz_pull_iff.mpr ⟨lorentz_eta _, h.ice_det i⟩, ?_⟩
  have l := neg_lt_zero.mpr (pow_pos (h.A i) 2)
  rw [ice_pull, inv_spaceBlock l.ne (scalar (pow_pos (h.B i) 2))]
  exact inv_lt_zero.mpr l

end Valid

/-! ## Boxed pose -/

namespace Boxed
variable {S : Box}

lemma ice (S : Box) (i) : (fromBox S).ice i = S.D i := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← show ∀ x, (fromBox S).snow i x = (fromBox S).ice i *ᵥ x by rw [snow_eq]; exact fun _ => rfl,
    snow, Box.D_mulVec, ← tx_smul]
  simp only [fromBox, div_eq_mul_inv, smul_smul]
  rw [mul_comm (-Box.sign i), mul_assoc]

variable (h : S.Valid)
include h

lemma white (w : j.White i x) : Pale ((fromBox S).snow i) x (lit S x) := by
  have m : x ∈ S.Core i (-3.7) := by
    refine ⟨w.mem, (w.lt.trans j.tiny).trans_le ?_⟩
    rw [h.radius_core i le_rfl]
    exact div_le_div_of_nonneg_left Box.speed_pos.le (by norm_num) (by norm_num)
  exact ⟨by rw [jac_snow, ice]; exact h.D_det _,
    by rw [jac_snow, ice]; exact h.met_core _ m, h.root_core _ m⟩

lemma mark (i) : (fromBox S).mark i = S.loc i := by
  funext x
  rw [Box.loc, Portal.loc, h.σ, one_mul]
  rfl

lemma shows (m : On i x) :
    Shows ((fromBox S).mark i) x (S.p.rad i).pulse (Box.sign i) (lit S x) := by
  rw [mark h]
  refine ⟨m.off, fun g e => ?_⟩
  have l : (S.loc i x).2 < S.top i :=
    top h.toDry i m.row.1 (m.row.2.trans (by norm_num))
  rw [render_id m.off e ((h.loc_cd m.off l).differentiableAt (by simp))
    (h.regular_one l g).smooth.differentiableAt_one
    (m.around.mono fun _ w => h.point_loc i w.off)]
  have k : (S.panel i).atFrame (S.loc i x) g = x := by
    rw [Panel.atFrame, e]; exact h.point_loc i m.off
  have v := h.view i l g
  have a := h.arc i l g
  rw [k] at v a
  refine ⟨v, m.ne, h.root_profile _, a.congr fun z l => ?_⟩
  rw [beam, Pulse.f, ite_eq_left l, Radial.f_eq_pulse_gas _ _ l]

/-- Pose by reading a static box. -/
lemma pose (F : j.F θ = fromBox S) (P : S.p = j.P θ) : j.Pose θ (lit S) where
  blank := by rw [lit, h.g_zero, h.root_zero]; rfl
  base := by simpa only [face_false] using! h.base false
  shows m := by rw [F, ← P]; exact shows h m.toOn
  pale m := by rw [F]; exact white h m
  det := (j.valid θ).snow_det

end Boxed

/-! ## Geometry in chamber variables

`C` is the coframe on chamber-coordinate vectors. On applying it
we read off the time and radial components with no need for a
global inverse height function.
-/

def C (o : Oar) (i : Bool) (u : V 4) (g : SO) : Mat 4 4 :=
  co (o.mark i) (into i u) g * jacmat (into i) u

namespace Valid
variable (h : o.Valid p 0.141) (m : rad (sp u) ∈ row)

include m in
lemma on (i) : On i (into i u) :=
  ⟨into_mem i u, by simpa [rod]⟩

lemma ray_into (i) (u) : ray (into i u) = ray u := Box.dir_into i u

include h m

lemma C_apply (i g v) :
    o.C i u g *ᵥ v = packCLE (
      (v 0 - deriv (o.L i) (rad (sp u)) * (ray u ⬝ᵥ sp v),
       deriv (o.y i) (rad (sp u)) * (ray u ⬝ᵥ sp v)),
      g.upᵀ *ᵥ fderiv ℝ ray u v) := by
  have w := on m i
  have c := (contDiff_into i).contDiffAt (x := u) |>.differentiableAt (by simp)
  have a := (h.cd_mark w).differentiableAt (by simp)
  rw [C, ← Matrix.mulVec_mulVec, jacmat_mulVec, co_apply,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ a c,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (ray_d w.off) c,
    show ray ∘ into i = ray from funext (ray_into i)]
  congr 2
  have X : Fwd (txCLE 3).symm u v (u 0, sp u) (v 0, sp v) :=
    .of_df (txCLE 3).symm.differentiableAt
      (DFunLike.congr_fun (txCLE 3).symm.hasFDerivAt.fderiv v)
  have l := rad_pos_iff.mp m.1
  have r := X.snd.thenDo (.of_df (differentiableAt_rad l) (fderiv_rad l (sp v)))
  have L := r.chain ((h.L i _ m).differentiableAt (by simp)).hasDerivAt
  have y := r.chain ((h.y i _ m).differentiableAt (by simp)).hasDerivAt
  exact (((X.fst.sub L).prod y).congr (g := (o.mark i) ∘ into i)
    (.of_forall fun t => by simp [mark, stern, rod]; exact ⟨rfl, rfl⟩)).fd

lemma C_det (i) (e : g.ang = ray (into i u)) : (o.C i u g).det ≠ 0 := by
  rw [ray_into] at e
  have l := rad_pos_iff.mp m.1
  intro z
  obtain ⟨v, n, b⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  rw [h.C_apply m, ← map_zero packCLE] at b
  have d := packCLE.injective b
  simp only [Prod.mk_eq_zero, mul_eq_zero, (h.dy i _ m).ne', false_or] at d
  obtain ⟨⟨t, r⟩, a⟩ := d
  rw [r, mul_zero, sub_zero] at t
  have k : fderiv ℝ ray u v = 0 := by rw [← up l e, a, Matrix.mulVec_zero]
  rw [show ray = dir ∘ (spCLM 3) from rfl,
    fderiv_comp (f := spCLM 3) u (differentiableAt_dir l) (spCLM 3).differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    spCLM_apply, spCLM_apply, fderiv_dir l, ← ray, r, zero_smul, sub_zero,
    smul_eq_zero] at k
  have s := k.resolve_left (inv_ne_zero m.1.ne')
  exact n (by rw [← tx_sp v, t, s, tx_zero_zero])

lemma frame_eq (e : g.ang = ray (into i u)) :
    frame (o.mark i) (into i u) g = jacmat (into i) u * (o.C i u g)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_assoc, ← C, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.C_det m i e))]

lemma frame_ok (e : g.ang = ray (into i u)) :
    (frame (o.mark i) (into i u) g).det ≠ 0 := by
  have d := h.C_det m i e
  rw [C, Matrix.det_mul] at d
  exact frame_det.mpr (left_ne_zero_of_mul d)

lemma rows (e : g.ang = ray (into i u)) (s y w) :
    let v := (o.C i u g)⁻¹ *ᵥ pack4 s y w
    let r := rad (sp u)
    v 0 = s + deriv (o.L i) r / deriv (o.y i) r * y ∧
    tx 0 (sp u) ⬝ᵥ v = r / deriv (o.y i) r * y := by
  intro v r
  have k : o.C i u g *ᵥ v = packCLE ((s, y), w) := by
    unfold v
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.C_det m i e)),
      Matrix.one_mulVec]
    rfl
  rw [h.C_apply m] at k
  have d := packCLE.injective k
  simp only [Prod.mk.injEq] at d
  rw [← d.1.1, ← d.1.2]
  have z : deriv (o.y i) r ≠ 0 := (h.dy i _ m).ne'
  constructor
  · dsimp [r] at *
    field_simp
    ring
  · conv_lhs => rw [← tx_sp v, dot_tx, zero_mul, zero_add, ← rad_smul_dir (sp u)]
    rw [smul_dotProduct, smul_eq_mul, ← ray]
    dsimp [r] at *
    field_simp

variable {G : Mat 4 4} {a : ℝ}

lemma view (e : g.ang = ray (into i u))
    (f : FrameEq G (o.C i u g)⁻¹ ((p.rad i).q (o.y i (rad (sp u)))) a) :
    View G (o.C i u g)⁻¹ ((p.rad i).q (o.y i (rad (sp u)))) a 1 := by
  have t := h.dy i _ m
  refine f.view_of_mulVec (one_mul _) ?_ ?_ (fun w => ?_) <;> rw [(h.rows m e ..).1]
  · simpa using div_pos (h.dL i _ m) t
  · rw [one_mul, mul_comm, ← mul_div_assoc, one_add_div t.ne']
    exact div_pos (h.slope i _ m) t
  · simp

lemma radial (e : g.ang = ray (into i u))
    (f : FrameEq G (o.C i u g)⁻¹ ((p.rad i).q (o.y i (rad (sp u)))) a)
    (s : 0.104 ≤ rad (sp u)) :
    (SmoothBranching.Cone.ofSlice G).temporal (tx 0 (sp u)) := by
  have q := h.pair.q_pos _ _ (h.high i _ m s) (h.top i _ m)
  have b := div_pos m.1 (h.dy i _ m)
  refine (h.view m e f).temporal_of_radial (a := 0) ?_ (mul_pos one_pos b)
    (by simpa using mul_pos q b)
  refine dot_ext fun v => pack4_cases (fun y z w => ?_) v
  rw [transpose_mulVec_dot, (h.rows m e ..).2, dot_pack4, zero_mul, zero_dotProduct]
  simp

end Valid

/-! ## Minkowski profile on the vacuum taper -/

def gardenMap (o : Oar) (i : Bool) (x : V 4) :=
  garden.point (o.mark i x) (ray x)

/-- Pulled-back Minkowski metric off axis in one chamber. -/
def frost (o : Oar) (i : Bool) (x : V 4) :=
  pull (eta 4) (jacmat (o.gardenMap i) x)

lemma Both.garden {t z} (b : o.Both t z 0.141) (m : On i x) :
    o.gardenMap i x = tx
      (-(exp (-stern i x) * t.fn i (rod i x)))
      ((exp (-stern i x) * z.fn i (rod i x)) • ray x) := by
  have a := b.at_r i _ m.row
  have y := a.neg.ne
  simp only [gardenMap, Sphere.garden, mark, sub_eq_add_neg, neg_add_rev, neg_neg, Real.exp_add,
    a.L_eq, a.y_eq]
  congr 1
  · field_simp
  · congr 1
    field_simp

namespace Valid
variable (h : o.Valid p 0.141) (v : Vac p)
include h v

lemma neg (m : On i x) : (o.mark i x).2 < 0 :=
  (h.top i _ m.row).trans_eq (v.top _)

lemma garden_d (m : On i x) : DifferentiableAt ℝ (o.gardenMap i) x :=
  ((smooth_garden (h.neg v m).ne (ray x)).differentiableAt_one).comp
    (g := Function.uncurry garden.point) x
    (((h.cd_mark m).differentiableAt (by simp)).prodMk (ray_d m.off))

lemma garden_turn (m : On i x) (k : On (!i) x) :
    o.gardenMap (!i) x = eta 4 *ᵥ o.gardenMap i x := by
  have b := h.both v
  have d := (b.iff v (by norm_num) (by norm_num)).mp h
  have l := m.rod_turn ▸ k.row.2
  rw [b.garden k, b.garden m, m.stern_turn, m.rod_turn, neg_sub,
    sub_eq_add_neg, add_comm, Real.exp_add, mul_assoc, d.turn_t i _ m.row l,
    mul_assoc, d.turn_z i _ m.row l, Box.eta_block, spaceBlock_mulVec_tx]
  simp

lemma frost_turn (m : On i x) (k : On (!i) x) :
    o.frost (!i) x = o.frost i x := by
  have a := (eta 4).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp x
    (h.garden_d v m).hasFDerivAt
  have e := (a.congr_of_eventuallyEq
    ((m.around.and k.around).mono fun _ z => h.garden_turn v z.1 z.2)).fderiv
  have j : jacmat (o.gardenMap (!i)) x = eta 4 * jacmat (o.gardenMap i) x := by
    apply Matrix.ext_of_mulVec_single
    intro s
    rw [jacmat_mulVec, ← Matrix.mulVec_mulVec, jacmat_mulVec, e]
    rfl
  have t : pull (eta 4) (eta 4) = eta 4 := by
    rw [pull, (lorentz_eta _).isSymm.eq, eta_mul_eta, Matrix.one_mul]
  rw [frost, j, pull_mul, frost, t]

end Valid

end Oar

/-! ## Exact endpoint -/

namespace On

lemma time (m : On i x) :
    x 0 = Box.sign i * (exp (-stern i x) * Taper.Q (rod i x)) := by
  conv_lhs => rw [← into_outof m.mem, into, Box.turn_time_sign,
    ← tx_sp (outof i x), ofI_tx _ m.space]
  rfl

private lemma radius_false (m : x ∈ port false) :
    rad (sp x) = exp (-stern false x) * rod false x := by
  conv_lhs => rw [← into_outof m, into, turn_false, sp_ofI, rad_smul,
    abs_of_pos (Real.exp_pos _)]
  rfl

lemma radius (m : On i x) :
    exp (-stern i x) * Taper.Z.fn i (rod i x) = 8 * rad (sp x) := by
  rw [radius_false (Box.mem_port _ m.off)]
  cases i
  · simp [Taper.Z]; ring
  · rw [show false = !true by rfl, m.stern_turn, m.rod_turn, neg_sub, sub_eq_add_neg,
      Real.exp_add]
    simp [Taper.Z]; ring

end On

/-- At endpoint the Minkowski prescription agrees with the
linear near-axis formula throughout the radial patch. -/
lemma Taper.Final.endpoint (h : Taper.Final o) (m : On i x) :
    o.gardenMap i x = o.snow i x := by
  obtain ⟨ε, _, b⟩ := h
  rw [b.garden m, m.radius, ← smul_smul, ray, rad_smul_dir,
    Oar.snow, b.a, b.b, m.time]
  congr 1
  cases i <;> simp [Taper.T, Box.sign] <;> ring

lemma Taper.Final.pull (h : Taper.Final o) (i) :
    pull (eta 4) (o.ice false) = pull (eta 4) (o.ice i) := by
  obtain ⟨ε, _, b⟩ := h
  rw [Oar.ice_pull, Oar.ice_pull, b.a, b.b]
  rfl

lemma frost_ice (e : o.gardenMap i =ᶠ[𝓝 x] o.snow i) :
    o.frost i x = pull (eta 4) (o.ice i) := by
  rw [← o.jac_snow i x, Oar.frost]
  unfold jacmat pd
  rw [e.fderiv_eq]

/-! ## Installing the static metric -/

namespace Plan
open SmoothBranching.Extensions

/-- Prescription for the Lamp at a point in the vacuum case. -/
structure Carpet (j : Plan) (θ : ℝ) (x : V 4) (L : Lamp) : Prop where
  blank : x = 0 → L = Stage.blank
  dark : L.root = 0
  frost (i : Bool) : On i x → L.mat = (j.F θ).frost i x
  ice (i : Bool) : j.White i x → L.mat = pull (eta 4) ((j.F θ).ice i)

private lemma dark (A : Mat 4 4) : ∃ L : Lamp, L.root = 0 ∧ L.mat = pull (eta 4) A :=
  ⟨⟨EAlg.ten _, 0⟩, rfl, EAlg.mat_ten_of_isSymm ((lorentz_eta 4).isSymm.pull _)⟩

lemma White.frost (w : j.White i x) (z : θ ∈ Icc (0 : ℝ) 1) (m : On i x) :
    (j.F θ).frost i x = pull (eta 4) ((j.F θ).ice i) :=
  frost_ice ((w.around.and m.around).mono fun _ a => (a.1.garden_match z a.2.row.1).symm)

lemma carpet (z : θ ∈ Icc (0 : ℝ) 1) (v : Vac (j.P θ)) (x) :
    ∃ L, j.Carpet θ x L := by
  by_cases r : ∃ i, On i x
  · obtain ⟨i, m⟩ := r
    obtain ⟨L, d, g⟩ : ∃ L : Lamp, L.root = 0 ∧ L.mat = (j.F θ).frost i x := dark _
    have a c (l : On c x) : L.mat = (j.F θ).frost c x := by
      rcases show c=i ∨ c=(!i) by cases c <;> cases i <;> decide with rfl|rfl
      · exact g
      rw [(j.valid θ).frost_turn v m l]; exact g
    refine ⟨L, fun e => (m.ne e).elim, d, a, fun c w => ?_⟩
    have l : On c x :=
      ⟨w.mem, rad_pos_iff.mpr (Box.outof_ne _ m.off),
        (w.lt.trans j.small).trans (by norm_num)⟩
    exact (a c l).trans (w.frost z l)
  by_cases s : ∃ i, j.White i x
  · obtain ⟨i, w⟩ := s
    obtain ⟨L, d, g⟩ := dark ((j.F θ).ice i)
    exact ⟨L, fun e => (w.ne e).elim, d, fun c m => (r ⟨_, m⟩).elim,
      fun c l => by rw [w.either (.inr l)]; exact g⟩
  exact ⟨blank, fun _ => rfl, rfl, fun _ m => (r ⟨_, m⟩).elim,
    fun _ w => (s ⟨_, w⟩).elim⟩

/-- Can use **constant** metric at endpoint. -/
lemma last_carpet (j : Plan) :
    ∃ L : Lamp, L.root = 0 ∧ ∀ x, j.Carpet 1 x (fixed L x) := by
  obtain ⟨L, d, g⟩ := dark ((j.F 1).ice false)
  refine ⟨L, d, fun x => ⟨fun e => by rw [fixed, ite_eq_left e], ?_, ?_, ?_⟩⟩
  · rw [fixed]; split; exact rfl; exact d
  · intro i m
    rw [fixed, ite_eq_right m.ne, g, frost_ice
      (m.around.mono fun _ l => j.trip.last.endpoint l)]
    exact j.trip.last.pull _
  · intro i w
    rw [fixed, ite_eq_right w.ne, g]
    exact j.trip.last.pull _

/-! ## Temporal check -/

open Box.Construction

/-- Vacuum installation by pullback (prior to checking temporal properties). -/
structure Rug (j : Plan) (θ : ℝ) (J : V 4 → Lamp) : Prop where
  vac : Vac (j.P θ)
  all (y : V 4) : j.Carpet θ y (J y)

namespace Rug

variable {J : V 4 → Lamp} (h : j.Rug θ J)
include h

lemma carpet_frame (m : rad (sp u) ∈ Oar.row) (e : g.ang = ray (into i u)) :
    FrameEq (met (metricOf J) (into i u))
      (frame ((j.F θ).mark i) (into i u) g)
      (((j.P θ).rad i).pulse.q ((j.F θ).mark i (into i u)))
      (area ((j.P θ).rad i).pulse ((j.F θ).mark i (into i u))) := by
  have w := Oar.Valid.on m i
  have n := (j.valid θ).neg h.vac w
  have k := h.vac.core i n
  have d := ((j.valid θ).cd_mark w).differentiableAt (by simp)
  have a : met (metricOf J) (into i u) = (j.F θ).frost i (into i u) :=
    (h.all _).frost i w
  rw [a, Oar.frost, area]
  simp only [Radial.pulse, k.q, k.R]
  exact garden_frame w.off e d (.of_forall fun _ => rfl) n.ne ((j.valid θ).frame_ok m e)

/-- Temporal properties in chamber variables via coframe calculations. -/
lemma chamber (m : rad (sp u) ∈ Oar.row) (e : g.ang = ray (into i u)) :
    ∃ b, View (gi (face i (metricOf J)) u) ((j.F θ).C i u g)⁻¹
        (((j.P θ).rad i).pulse.q ((j.F θ).mark i (into i u))) b 1 ∧
      (0.104 ≤ rad (sp u) →
        (SmoothBranching.Cone.ofSlice (gi (face i (metricOf J)) u)).temporal (tx 0 (sp u))) := by
  have v := j.valid θ
  have c := frame_chamber (h.carpet_frame m e) (v.frame_eq m e)
    (mul_div_cancel₀ _ (Real.exp_pos _).ne').symm
  have q : (((j.P θ).rad i).pulse.q ((j.F θ).mark i (into i u))) =
      ((j.P θ).rad i).q ((j.F θ).y i (rad (sp u))) := by simp [Oar.mark, rod, Radial.pulse]
  rw [q] at c ⊢
  exact ⟨_, v.view m e c, v.radial m e c⟩

lemma slice (i) (r : rad (sp u) ≤ 0.14) :
    Sliced (gi (face i (metricOf J)) u) := by
  by_cases z : sp u = 0
  · have w : j.White i (into i u) := ⟨into_mem .., by simpa [rod, z] using j.a_pos.trans j.ab⟩
    refine sliced_axis ?_ z
    have t : met (metricOf J) (into i u) = _ := (h.all _).ice i w
    rw [t]
    exact (j.valid θ).ice_slice i
  have m : rad (sp u) ∈ Oar.row := ⟨rad_pos_iff.mpr z, r.trans_lt (by norm_num)⟩
  obtain ⟨g, e⟩ := Glass.angle (Oar.Valid.on m i).off
  exact (h.chamber m e).choose_spec.1.sliced

/-- Thus also base properties by the two-chamber criterion. -/
lemma base : ∀ i, Base (face i (metricOf J)) := by
  refine base_of_chambers_given light_i (fun i _ => h.slice i) ?_
  intro i u l
  have m : rad (sp u) ∈ Oar.row := ⟨lt_of_lt_of_le (by norm_num) l.1, l.2.trans_lt (by norm_num)⟩
  obtain ⟨g, e⟩ := Glass.angle (Oar.Valid.on m i).off
  exact (h.chamber m e).choose_spec.2 l.1

/-- Return to Cartesian frames with orientation now known;
the installation property follows (brightnesses vanish on both sides). -/
lemma shows (m : rad (sp u) ∈ Oar.row) (r : rad (sp u) ≤ 0.14) (i) :
    Shows ((j.F θ).mark i) (into i u) ((j.P θ).rad i).pulse (Box.sign i) (J (into i u)) := by
  have w := Oar.Valid.on m i
  have d := (h.all (into i u)).dark
  refine ⟨w.off, fun g e => ⟨view_cart_of_base (h.carpet_frame m e) ((j.valid θ).frame_eq m e)
    r (h.chamber m e).choose_spec.1 (h.base i), w.ne, by rw [d]; exact Render.Gas.Profile.zero, ?_⟩⟩
  have a : (J (into i u)).beam (into i u) = 0 := by
    funext t
    simp [Lamp.beam, Render.Gas.promote, d]
  rw [a]
  have f := (h.vac.core i ((j.valid θ).neg h.vac w)).f
  refine (ArcRoot.zero ..).congr (fun z p => ?_)
  rw [Glass.beam, Pulse.f, ite_eq_left p, ← Radial.f_eq_pulse_gas _ _ p, f, mul_zero]
  rfl

lemma pose : j.Pose θ J where
  blank := (h.all _).blank rfl
  base := by simpa only [face_false] using h.base false
  shows m := by rw [← into_outof m.mem]; exact h.shows m.row (m.lt.trans j.top).le _
  pale w := ⟨(j.valid θ).snow_det _ _, by rw [Oar.jac_snow]; exact (h.all _).ice _ w,
    (h.all _).dark⟩
  det := (j.valid θ).snow_det

end Rug

lemma vac_pose (z : θ ∈ Icc (0 : ℝ) 1) (v : Vac (j.P θ)) : ∃ J, j.Pose θ J :=
  ⟨_, Rug.pose ⟨v, fun x => (carpet z v x).choose_spec⟩⟩

lemma box_pose (f : j.F θ = Oar.fromBox (j.B (j.P θ))) :
    j.Pose θ (lit (j.B (j.P θ))) :=
  Oar.Boxed.pose (j.trip.maker.valid (j.pair θ)) f (j.trip.maker.pair _)

/-- Thus any plan has its static catalog. -/
lemma catalog (j : Plan) : j.Catalog where
  start := box_pose j.trip.start
  last := let ⟨L, d, r⟩ := j.last_carpet
          ⟨L, d, Rug.pose ⟨j.trip.vac, r⟩⟩
  poses θ z :=
    (j.trip.static θ).elim (fun f => ⟨_, box_pose f⟩) (vac_pose z)

end Plan

/-! ## Delivery -/

/-- Combine the staircase seam excursion, its radial gauge adjustment,
and both placements. In the inward excursion we include a taper at
the vacuum end, so the core will be exactly constant there. -/
theorem makeProps [DisplayAPI] [CurvatureAPI] [Seam.API] [Wrap.RawAPI] : Props := by
  constructor
  intro test G B t n columns stair maker ht anchor hn small
  have v : Vac (G 0) := ⟨stair.valid _, by rw [stair.live]; exact lt_irrefl _⟩
  obtain ⟨f, c, a, b, F, k⟩ := voyage maker ⟨stair.valid, stair.smooth⟩ v t
  have l : ∀ i, (G t).Small i (n + 1 + 21) := by
    intro i
    have m := small i
    unfold Pair.Small at m ⊢
    push_cast at m ⊢
    linarith only [m]
  obtain ⟨S, U, V, r, s⟩ := Reel.supply columns stair ht anchor (by omega) l c a b
  refine ⟨s.moves (stair.valid _) (by omega) (by omega), ?_⟩
  obtain ⟨j, e, d, p, -⟩ := plan r.stationary.strip k
  have w : Tape.Inner U j.S (n + 1) j.P := by rwa [e, p]
  obtain ⟨g, h⟩ := w.carousel j.catalog
  rw [d, p, Function.comp_apply, a] at h
  exact ⟨_, _, h.stage (by omega)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Stage.makeProps

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Stage
