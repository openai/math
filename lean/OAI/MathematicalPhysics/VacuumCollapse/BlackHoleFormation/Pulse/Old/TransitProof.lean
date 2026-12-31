module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Land
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Tuned
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Induced
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Cuts

/-!
# A transit for mass balance

* Extend the *chart* near the seam smoothly along scri. First get a
  collar in the correct marking, with Bondi calibration there but the
  gauge still free off scri, and retaining AP gauge and metric agreement
  with the given chart near the seam. This reduces to extension
  with convex requirements (`Start`).
* Use local collar normalization. This preserves metric agreement
  at the seam. Metric pullback and scri identification give the
  calibrated marking shear on the whole of scri.
* For pulse input, the early Minkowski result on the past cone
  kills divided curvature on early scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.NP
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open AP.Scri Kerr Collar

namespace Transit

/-- Quiet spacetime and an old solution, matched through a seam. -/
structure World where
  r : Rig
  a : V 4 → V 4
  fill : Filling
  row : ADS.Star.Row
  sol : Sol
  B : Bridge
  k : ℕ
  M : ℝ
  ε : ℝ
  U : Set ℝ
  rig : r.Good
  size : 0 < M
  past : fill.Good r a
  ok : sol.Good k row ε r fill
  tuned : sol.Rigged B M ε a fill U
  seam : sol.b.v ∈ U

namespace World
variable (c : World)

abbrev v := c.sol.b.v

def cylPt (p : V 4) := News.Insignia.old c.M (c.B.send (p 0) (ang p))

def z (p : V 4) := c.a (cylPt c p)

def collar (y : Change) :=
  transfer c.ε y.map y.factor c.fill.toCap

lemma good : c.B.Good := c.tuned.good

lemma unit : 0 < c.ε := by
  have h := c.good.unit
  rw [c.tuned.scale] at h
  exact (div_pos_iff_of_pos_left c.size).mp h

lemma parametrizes : News.Parametrizes c.a := c.past.valid.parametrizes

def w := c.past.frame.choose

lemma frame : News.Round c.fill.g c.fill.Ω c.a c.w c.past.frame.choose_spec.choose :=
  c.past.frame.choose_spec.choose_spec.1

open NullInfinity.Radiation.Frames
variable {p : V 4}

/-- Required calibration of the conformal factor at scri. -/
def R (p : V 4) := c.w (c.cylPt p) / (c.ε * c.B.ratio (ang p))

lemma cyl_mem (hp : x p < 2) : c.cylPt p ∈ cyl :=
  News.old_mem.mpr (c.good.cyl_send _ (rad_ang hp))

lemma z_mem (hp : x p < 2) : c.z p ∈ scri \ {0} :=
  c.parametrizes.bij.mapsTo (c.cyl_mem hp)

lemma zero (hp : x p < 2) : c.fill.Ω (c.z p) = 0 :=
  c.past.valid.zero _ (c.z_mem hp).1

lemma cd_cyl (hp : x p < 2) : ContDiffAt ℝ ∞ c.cylPt p :=
  (News.cd_old c.size).contDiffAt.comp p
    ((c.good.cd_send _ (rad_ang hp)).comp p
      ((contDiffAt_apply ..).prodMk (contDiffAt_ang hp)))

lemma cd_z (hp : x p < 2) : ContDiffAt ℝ ∞ c.z p :=
  (c.parametrizes.cd _ (c.cyl_mem hp)).comp p (c.cd_cyl hp)

lemma R_pos (hp : x p < 2) : 0 < c.R p :=
  div_pos (c.frame _ (c.cyl_mem hp)).positive
    (mul_pos c.unit (c.good.pos (rad_ang hp)))

lemma cd_R (hp : x p < 2) : ContDiffAt ℝ ∞ c.R p :=
  ((c.frame _ (c.cyl_mem hp)).cdW.comp p (c.cd_cyl hp)).div
    (contDiffAt_const.mul ((c.good.cd_ratio (rad_ang hp)).comp p (contDiffAt_ang hp)))
    (mul_pos c.unit (c.good.pos (rad_ang hp))).ne'

/-! ## Transferring the intrinsic round calibration -/

lemma cyl_sp : sp ∘ c.cylPt = c.B.turn ∘ ang := by
  funext y
  rw [Function.comp_apply, cylPt, News.old_sp, Bridge.send, sp_tx]
  rfl

lemma tangent (hp : x p < 2) (ξ : V 4) :
    sp (c.cylPt p) ⬝ᵥ sp (fderiv ℝ c.cylPt p ξ) = 0 := by
  have unit : rad (sp (c.cylPt p)) = 1 := c.cyl_mem hp
  have hn := rad_pos_iff.mp (unit.symm ▸ zero_lt_one)
  have h : rad ∘ sp ∘ c.cylPt =ᶠ[𝓝 p] fun _ => 1 :=
    (ev_lt hp).mono fun _ => c.cyl_mem
  have t := HasTan.of_diff (v := ξ) ((c.cd_cyl hp).differentiableAt infinity)
  have d := t.sp.comp (.of_diff (differentiableAt_rad hn))
  have e : fderiv ℝ (rad ∘ sp ∘ c.cylPt) p ξ = _ := d.eq
  rw [h.fderiv_eq, fderiv_fun_const, fderiv_rad hn, dir_eq unit] at e
  exact e.symm

lemma screen (hp : x p < 2) (ξ : V 4) :
    AP.Scri.screen (ang p) *ᵥ fderiv ℝ ang p ξ = fderiv ℝ ang p ξ := by
  rw [AP.Scri.screen, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, ang_orth hp,
    MulOpposite.op_zero, zero_smul, sub_zero, Matrix.one_mulVec]

lemma cyl_angular (hp : x p < 2) (ξ : V 4) :
    sp (fderiv ℝ c.cylPt p ξ) = c.B.jac (ang p) *ᵥ fderiv ℝ ang p ξ := by
  have dt := (c.good.diffeo.2.1 _ (rad_ang hp)).differentiableAt infinity
  have t := HasTan.of_diff (v := ξ) ((c.cd_cyl hp).differentiableAt infinity)
  have e : fderiv ℝ (sp ∘ c.cylPt) p ξ = _ := t.sp.eq
  rw [← e, c.cyl_sp, fderiv_comp p dt (differentiableAt_ang hp), Bridge.jac,
    ← Matrix.mulVec_mulVec, screen hp, jacmat_mulVec]
  rfl

lemma screen_weight (hp : x p < 2) :
    c.ε * c.R p * c.B.ratio (ang p) = c.w (c.cylPt p) := by
  have he := c.unit
  have hn := c.good.pos (rad_ang hp)
  rw [R]
  field_simp

/-- Screen geometry in AP angles: use the induced metric (shared with II),
then the bridge conformality condition. -/
lemma round (hp : x p < 2) (ξ η : V 4) :
    (c.ε * c.R p)^2 *
      bil (c.fill.g (c.z p)) (fderiv ℝ c.z p ξ) (fderiv ℝ c.z p η) =
      fderiv ℝ ang p ξ ⬝ᵥ fderiv ℝ ang p η := by
  have based := based_of_round
    (g := c.fill.g) (Ω := c.fill.Ω)
    ⟨fun _ h => (Tuned.face_regular c.past h.1).1.isSymm,
      fun _ h => (Tuned.face_regular c.past h.1).2.differentiableAt infinity,
      fun _ h => c.past.valid.zero _ h.1⟩
    c.parametrizes c.frame (c.cyl_mem hp)
  unfold z
  rw [fderiv_fun_comp p
    (based.cd.differentiableAt infinity) ((c.cd_cyl hp).differentiableAt infinity),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply mul_left_cancel₀ (pow_pos (c.good.pos (rad_ang hp)) 2).ne'
  rw [← mul_assoc, mul_comm ((c.B.ratio _) ^ _), ← mul_pow, c.screen_weight hp,
    based.metric (c.tangent hp _) (c.tangent hp _),
    c.cyl_angular hp, c.cyl_angular hp, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, c.good.conformal (rad_ang hp), Matrix.smul_mulVec, screen hp,
    dotProduct_smul, smul_eq_mul]

lemma cyl_speed (hp : x p < 2) :
    fderiv ℝ c.cylPt p e₀ = (-(c.B.ratio (ang p) / c.ε)) • e₀ := by
  have t : HasTan p e₀ ang 0 := ⟨differentiableAt_ang hp, ange₀ hp⟩
  have hn := rad_ang hp
  have dt := (c.good.diffeo.2.1 _ hn).differentiableAt infinity
  have dr := (c.good.cd_ratio hn).differentiableAt infinity
  have da := (c.good.cd_off hn).differentiableAt infinity
  have ti : HasTan p e₀ (fun y => y 0) 1 := e₀_time ▸ (HasTan.id p e₀).eval 0
  have h := ((((t.comp (.of_diff da)).sub
    (((HasTan.const p _ c.B.R).mul (t.comp (.of_diff dr))).mul ti)).div_const c.M).tx
      (t.comp (.of_diff dt))).eq
  unfold cylPt
  simp only [Bridge.send, News.old_tx]
  rw [h]
  simp only [map_zero, zero_mul, mul_zero, add_zero, mul_one, zero_add, zero_sub]
  rw [e₀, ← tx_single_zero, ← tx_smul, mul_one, smul_zero]
  congr 1
  rw [c.tuned.scale]
  have he := c.unit
  have hM := c.size
  field_simp

/-- Calibration in generator direction. -/
lemma past_pairing (hp : x p < 2) (η : V 4) :
    (c.ε ^ 2 * c.R p) * bil (c.fill.g (c.z p)) (fderiv ℝ c.z p e₀) η =
      -fderiv ℝ c.fill.Ω (c.z p) η := by
  unfold z
  rw [fderiv_fun_comp p ((c.parametrizes.cd _ (c.cyl_mem hp)).differentiableAt infinity)
      ((c.cd_cyl hp).differentiableAt infinity),
    ContinuousLinearMap.comp_apply, c.cyl_speed hp, map_smul,
    (c.frame _ (c.cyl_mem hp)).gradient, bil_smul_left, ← c.screen_weight hp, pd, e₀]
  have he := c.unit
  field_simp

/-! ## A convex local extension problem -/

/-- Pointwise conditions. Convex, and also preserved when blending
with *variable* convex weights since values agree on scri. -/
structure Start (y : Change) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ y.map p
  cd_factor : ContDiffAt ℝ ∞ y.factor p
  enters : 0 < x p → rad (sp (y.map p)) < y.map p 0
  mark : x p = 0 → y.map p = c.z p
  scale : x p = 0 → y.factor p = c.R p
  through : x p = 0 → ∃ d : ℝ, 0 < d ∧ ∀ ξ,
    fderiv ℝ c.fill.Ω (c.z p) (fderiv ℝ y.map p ξ) = d * fderiv ℝ x p ξ

/-- Available absent seam-matching: simply go in the old coordinate
time direction for nonzero depth. -/
def basic : Change := ⟨fun p => c.z p + x p • e₀, c.R⟩

lemma basic_start (hp : x p < 2) : c.Start c.basic p where
  cd := (c.cd_z hp).add ((contDiffAt_x hp).smul contDiffAt_const)
  cd_factor := c.cd_R hp
  enters hx := by
    change rad (sp (c.z p + x p • e₀)) < c.z p 0 + x p * e₀ 0
    rw [e₀_time, sp_add, sp_smul, e₀, sp_single_zero, smul_zero, add_zero, (c.z_mem hp).1.1]
    simpa
  mark hx := by simp [basic, hx]
  scale _ := rfl
  through hx := by
    obtain ⟨hs, hn⟩ := c.z_mem hp
    have pos : 0 < fderiv ℝ c.fill.Ω (c.z p) e₀ := by
      rw [(c.past.face hs).2]
      exact c.rig.pd_pos hs hn
    refine ⟨_, pos, fun ξ => ?_⟩
    have t := HasTan.of_diff (v := ξ) ((c.cd_z hp).differentiableAt infinity)
    have tΩ := t.comp (.of_diff ((Tuned.face_regular c.past hs).2.differentiableAt infinity))
    have e : (fun q => c.fill.Ω (c.z q)) =ᶠ[𝓝 p] fun _ => 0 :=
      (ev_lt hp).mono fun _ => c.zero
    have z0 := tΩ.eq.symm
    rw [e.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply] at z0
    have e : fderiv ℝ c.basic.map p ξ = _ :=
      (t.add ((HasTan.of_diff (differentiableAt_x hp)).smul (.const _ _ e₀))).eq
    rw [e, hx, zero_smul, add_zero, map_add, z0, zero_add, map_smul, smul_eq_mul, mul_comm]

lemma cone_convex : Convex ℝ {q : V 4 | rad (sp q) < q 0} := by
  rw [convex_iff_openSegment_subset]
  rintro z hz w hw _ ⟨a, b, ha, hb, _, rfl⟩
  rw [mem_ofPred, sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans_lt ?_
  rw [rad_smul, rad_smul, abs_of_pos ha, abs_of_pos hb]
  exact add_lt_add ((mul_lt_mul_of_pos_left hz ha)) ((mul_lt_mul_of_pos_left hw hb))

def blend (w : V 4 → ℝ) (y z : Change) : Change where
  map p := (1 - w p) • y.map p + w p • z.map p
  factor p := (1 - w p) * y.factor p + w p * z.factor p

variable {c} {y z' : Change}
lemma blend_start {w : V 4 → ℝ} (cw : ContDiffAt ℝ ∞ w p) (hw : w p ∈ Icc 0 1)
    (hy : c.Start y p) (hz : c.Start z' p) : c.Start (blend w y z') p where
  cd := ((contDiffAt_const.sub cw).smul hy.cd).add (cw.smul hz.cd)
  cd_factor := ((contDiffAt_const.sub cw).mul hy.cd_factor).add (cw.mul hz.cd_factor)
  enters hx := cone_convex (hy.enters hx) (hz.enters hx) (sub_nonneg.mpr hw.2) hw.1
    (sub_add_cancel ..)
  mark hx := by
    simp only [blend, hy.mark hx, hz.mark hx, ← add_smul, sub_add_cancel, one_smul]
  scale hx := by
    simp only [blend, hy.scale hx, hz.scale hx, ← add_mul, sub_add_cancel, one_mul]
  through hx := by
    obtain ⟨d, hd, dy⟩ := hy.through hx
    obtain ⟨e, he, dz⟩ := hz.through hx
    have pos : (1 - w p) • d + w p • e ∈ Ioi 0 :=
      (convex_Ioi (0 : ℝ)) hd he (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel ..)
    refine ⟨_, pos, fun ξ => ?_⟩
    have ty := HasTan.of_diff (v := ξ) (hy.cd.differentiableAt infinity)
    have tz := HasTan.of_diff (v := ξ) (hz.cd.differentiableAt infinity)
    have t := HasTan.of_diff (v := ξ) (cw.differentiableAt infinity)
    have e : fderiv ℝ (blend w y z').map p ξ = _ :=
      ((((HasTan.const _ _ (1 : ℝ)).sub t).smul ty).add (t.smul tz)).eq
    simp only [e, hy.mark hx, hz.mark hx, map_add, map_smul, dy, dz, smul_eq_mul]
    ring

lemma Start.congr (hy : c.Start y p)
    (hm : z'.map =ᶠ[𝓝 p] y.map) (hf : z'.factor =ᶠ[𝓝 p] y.factor) :
    c.Start z' p where
  cd := hy.cd.congr_of_eventuallyEq hm
  cd_factor := hy.cd_factor.congr_of_eventuallyEq hf
  enters := hm.eq_of_nhds.symm ▸ hy.enters
  mark := hm.eq_of_nhds.symm ▸ hy.mark
  scale := hf.eq_of_nhds.symm ▸ hy.scale
  through := by rw [hm.fderiv_eq]; exact hy.through

lemma tangent_eq (hp : x p = 0)
    (cm : ContDiffAt ℝ ∞ y.map p)
    (mark : ∀ᶠ q in 𝓝 p, x q = 0 → y.map q = c.z q)
    {ξ : V 4} (h : fderiv ℝ x p ξ = 0) :
    fderiv ℝ y.map p ξ = fderiv ℝ c.z p ξ :=
  scri_tan hp h (.of_diff (cm.differentiableAt infinity))
    (.of_diff ((c.cd_z (hp.trans_lt zero_lt_two)).differentiableAt infinity))
    (mark.filter_mono nhdsWithin_le_nhds)

/-! ## Start near the seam -/

variable (c)

def joint : Change := ⟨c.sol.b.past.χ, c.sol.R⟩

lemma low {n} (hn : rad n = 1) : ap c.v 0 n ∈ c.sol.b.lo := by
  have h := c.ok.shape.cut
  exact h.ap_lo hn ⟨le_rfl, (h.bounds hn).1.le⟩

lemma at_seam {n} (hn : rad n = 1) :
    Aligned c.ε c.joint.map c.joint.factor c.fill c.sol.cap.g (ap c.v 0 n) ∧
      ∀ᶠ p in 𝓝 (ap c.v 0 n), x p = 0 → c.joint.map p = c.z p :=
  c.tuned.seam c.seam (x_polar c.v zero_lt_two hn)

lemma joint_start {n} (hn : rad n = 1) :
    ∀ᶠ p in 𝓝 (ap c.v 0 n), c.Start c.joint p := by
  have hk := c.low hn
  have hw := x_polar c.v zero_lt_two hn
  obtain ⟨a, mark⟩ := c.at_seam hn
  have cd := (a.link.self_of_nhdsWithin hw.ge).sm hw
  filter_upwards [mark.eventually_nhds,
    (eventually_nhdsWithin_iff.mp a.link).eventually_nhds,
    cd, eventually_nhdsWithin_iff.mp (c.ok.center _ hk.1),
    land c.rig c.ok.shape.past hk] with p mark match_at cd center hland
  have d (hp : x p = 0) (ξ) :
      fderiv ℝ x p ξ = c.joint.factor p *
        fderiv ℝ c.fill.Ω (c.z p) (fderiv ℝ c.joint.map p ξ) := by
    rw [← mark.self_of_nhds hp]
    exact Tuned.scale_fderiv hp c.past (hland.scri hp) cd.1 cd.2
      ((eventually_nhdsWithin_iff.mpr match_at).mono fun _ l => l.scale) ξ
  have h hp := (c.rig.interior_iff.mp (hland.interior hp)).2.1
  have pos (hp : x p = 0) := (match_at.self_of_nhds hp.ge).pos
  refine ⟨cd.1, cd.2, fun hp => (h hp).1,
    mark.self_of_nhds, fun hp => ?_, fun hp => ⟨_, inv_pos.mpr (pos hp), fun ξ => ?_⟩⟩
  -- Seam scale agrees with the required one by pairing time and depth.
  · have hl := hland.room
    have sym := (Tuned.face_regular c.past (c.z_mem hl).1).1.isSymm
    have cross := (center hp.ge).cross e₀
    rw [e₀_time, (match_at.self_of_nhds hp.ge).metric, smul_bil, Coord.pullback, bil_pull,
      jacmat_mulVec, jacmat_mulVec, mark.self_of_nhds hp, bil_comm sym,
      tangent_eq hp cd.1 mark (xe₀ hl)] at cross
    have d1 := d hp (AP.depthVec p)
    rw [show fderiv ℝ x p (AP.depthVec p) = 1 from x_depthVec hl] at d1
    have pair := c.past_pairing hl (fderiv ℝ c.joint.map p (AP.depthVec p))
    linear_combination (norm := ring)
      - c.R p * cross + c.joint.factor p * d1 + (c.joint.factor p)^2 * pair
  · rw [d hp, inv_mul_cancel_left₀ (pos hp).ne']

/-! ## Global extension -/

structure Extension (y : Change) : Prop where
  start {p : V 4} : x p < 2 → c.Start y p
  slot {n} : rad n = 1 →
    y.map =ᶠ[𝓝 (ap c.v 0 n)] c.joint.map ∧
    y.factor =ᶠ[𝓝 (ap c.v 0 n)] c.joint.factor

lemma extend : ∃ y, c.Extension y := by
  let S := ap c.v 0 '' {n | rad n = 1}
  let T := interior {p | c.Start c.joint p}
  have hS : IsClosed S :=
    ((isCompact_rad_eq 1).image (continuous_ap.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).isClosed
  have sub : S ⊆ T := by
    rintro _ ⟨n, hn, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (c.joint_start hn)
  obtain ⟨w, far, near, range⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ (V 4)) (n := ⊤) isOpen_interior.isClosed_compl hS
    (disjoint_compl_left.mono_right sub)
  refine ⟨blend w c.basic c.joint, ?_, ?_⟩
  · intro p hp
    by_cases ht : p ∈ T
    · exact blend_start w.contMDiff.contDiff.contDiffAt (range p)
        (c.basic_start hp) (interior_subset ht)
    · have h := far.filter_mono (nhds_le_nhdsSet (show p ∈ Tᶜ from ht))
      refine (c.basic_start hp).congr ?_ ?_ <;>
        exact h.mono fun q hq => by simp [blend, hq]
  · intro n hn
    have h := near.filter_mono (nhds_le_nhdsSet (show ap c.v 0 n ∈ S from ⟨_, hn, rfl⟩))
    constructor <;> exact h.mono fun q hq => by simp [blend, hq]

namespace Extension
variable {c} (e : c.Extension y)
include e

lemma tangent (hp : x p = 0) {ξ} (hξ : fderiv ℝ x p ξ = 0) :
    fderiv ℝ y.map p ξ = fderiv ℝ c.z p ξ := by
  have hl := hp.trans_lt zero_lt_two
  exact tangent_eq hp (e.start hl).cd
    ((ev_lt hl).mono fun _ h => (e.start h).mark) hξ

/-- Already a local chart by transversality and marking. -/
lemma det (hp : x p = 0) : (jacmat y.map p).det ≠ 0 := by
  have hl := hp.trans_lt zero_lt_two
  intro h
  obtain ⟨ξ, hξ, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [jacmat_mulVec] at hk
  obtain ⟨d, hd, hdΩ⟩ := (e.start hl).through hp
  have ht : fderiv ℝ x p ξ = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd.ne'
    rw [← hdΩ, hk, map_zero]
  rw [e.tangent hp ht] at hk
  have ha := (c.round hl ξ ξ).symm
  rw [hk, bil_zero_left, mul_zero, dotProduct_self_eq_zero] at ha
  have hv : ξ = ξ 0 • e₀ := by
    conv_lhs => rw [via_lift hl ξ]
    rw [ht, zero_smul, add_zero, Collar.lift, ha, smul_zero, e₀, ← tx_single_zero, ← tx_smul,
      mul_one, smul_zero]
  rw [hv, map_smul] at hk
  rcases smul_eq_zero.mp hk with hv' | hz
  · exact hξ (by rw [hv, hv', zero_smul])
  · have h := c.past_pairing hl (fderiv ℝ y.map p (AP.depthVec p))
    rw [hz, bil_zero_left, mul_zero, hdΩ, x_depthVec hl, mul_one] at h
    exact (neg_ne_zero.mpr hd.ne') h.symm

lemma ready (hp : x p = 0) :
    ∀ᶠ q in 𝓝[side] p, Ready ∞ y.map y.factor c.fill.toCap q := by
  have hl := hp.trans_lt zero_lt_two
  have s := e.start hl
  have mark := s.mark hp
  have hs : y.map p ∈ scri := mark.symm ▸ (c.z_mem hl).1
  have nonzero : y.map p ≠ 0 := mark.symm ▸ (c.z_mem hl).2
  have ht := hs.2
  have pos : 0 < y.factor p := (s.scale hp).symm ▸ c.R_pos hl
  have cy := s.cd.continuousAt
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ev_lt hl, cy.eventually_ne nonzero,
      ((continuous_apply 0).continuousAt.comp cy).eventually (gt_mem_nhds ht),
      cy.eventually (c.rig.scri_interior hs),
      (s.cd.jacmat (r := ∞) (by decide)).continuousAt.matrix_det.eventually_ne (e.det hp),
      s.cd_factor.continuousAt.eventually (lt_mem_nhds pos)]
    with q hl ne ht hK det pos (hq : 0 ≤ x q)
  have s := e.start hl
  have land : Land c.r q (y.map q) :=
    ⟨hl, ne, fun h => hK ⟨s.enters h, ht⟩,
      fun h => (s.mark h).symm ▸ (c.z_mem hl).1, fun h => (h.not_ge hq).elim⟩
  exact ⟨⟨s.cd, det, s.cd_factor, pos, fun _ => (ev_lt hl).mono fun _ h =>
    ⟨(e.start h).cd, (e.start h).cd_factor⟩⟩, land.clear c.rig c.past hq⟩

lemma metric (hp : x p = 0) (ξ η : V 4) :
    bil ((c.collar y).g p) ξ η =
      (c.ε * c.R p)^2 * bil (c.fill.g (c.z p))
        (fderiv ℝ y.map p ξ) (fderiv ℝ y.map p η) := by
  have s := e.start (hp.trans_lt zero_lt_two)
  rw [collar, transfer]
  change bil (_ • Coord.pullback _ _ _) _ _ = _
  rw [smul_bil, s.scale hp, Coord.pullback, bil_pull, s.mark hp, jacmat_mulVec, jacmat_mulVec]

variable [CurvatureAPI]

lemma admissible (hp : x p = 0) :
    ∀ᶠ q in 𝓝[side] p, Admits ∞ (c.collar y) q := by
  filter_upwards [e.ready hp, mem_nhdsWithin_of_mem_nhds (ev_lt (hp.trans_lt zero_lt_two))]
    with q h hl
  refine ⟨h.clear (by decide) c.unit.ne', hl, fun hq ξ => ?_, fun hq ξ η hξ hη => ?_⟩
  · have s := e.start hl
    have d : fderiv ℝ (c.collar y).Ω q ξ =
        c.R q * fderiv ℝ c.fill.Ω (c.z q) (fderiv ℝ y.map q ξ) := by
      rw [collar, h.face c.ε hq, s.mark hq, s.scale hq]; rfl
    change bil _ e₀ ξ = _
    rw [e.metric hq, e.tangent hq (xe₀ hl), d]
    linear_combination c.R q * (c.past_pairing hl (fderiv ℝ y.map q ξ))
  · rw [e.metric hq, e.tangent hq hξ, e.tangent hq hη, c.round hl]

omit e [CurvatureAPI] in
lemma copy_center {a b : Cartan.Cap} {k : ℕ∞ω}
    (hp : p ∈ side) (ha : Admits ∞ a p) (hb : Center k b p)
    (ho : a.Ω p = x p) (hg : a.g =ᶠ[𝓝[side] p] b.g) :
    Center ∞ a p := by
  refine ⟨ha, ho, fun ξ => ?_, fun hx => ?_⟩
  · rw [hg.self_of_nhdsWithin hp]
    exact hb.cross ξ
  · let T (g : V 4 → Mat 4 4) (q) :=
      ∑ i, bil (g q) (Collar.screen i q) (Collar.screen i q)
    have ht {g} (d : DifferentiableAt ℝ g p) : DifferentiableAt ℝ (T g) p := by
      apply DifferentiableAt.fun_sum
      intro i _
      have h := (cd_screen ha.lt i).differentiableAt infinity
      exact d.bil h h
    change fderiv ℝ (T a.g) p _ = 0
    rw [side_deriv hp (ht (ha.metric.contDiffAt.differentiableAt infinity))
        (ht ((hb.smooth hx).self_of_nhds.fst.differentiableAt infinity)) ?_]
    · exact hb.trace hx
    · exact hg.mono fun q h => by unfold T; rw [h]

lemma seam {n} (hn : rad n = 1) :
    ∀ᶠ q in 𝓝[side] (ap c.v 0 n),
      (c.collar y).g q = c.sol.cap.g q ∧ Center ∞ (c.collar y) q := by
  obtain ⟨map, factor⟩ := e.slot hn
  have hp := c.low hn
  have copy : ∀ᶠ q in 𝓝[side] (ap c.v 0 n),
      (c.collar y).Ω q = x q ∧ (c.collar y).g q = c.sol.cap.g q := by
    filter_upwards [(c.at_seam hn).1.link, mem_nhdsWithin_of_mem_nhds map.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds factor] with q h map factor
    change y.factor q * _ = _ ∧ (_ * y.factor q)^2 • _ = _
    change y.map =ᶠ[𝓝 q] c.joint.map at map
    rw [factor, map.eq_of_nhds, h.metric, Coord.pullback, Coord.pullback,
      map.eq_of_nhds, map.jacmat_eq]
    exact ⟨h.scale, rfl⟩
  filter_upwards [e.admissible (x_polar c.v zero_lt_two hn),
    c.ok.center _ hp.1, copy, self_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr copy]
    with q a b cop hq m
  refine ⟨cop.2, copy_center hq a b cop.1 ?_⟩
  exact m.mono fun _ => And.right

end Extension

end World
end Transit

namespace Transit.World

variable (c : World)

/-! ## Zero early curvature -/

open SmoothBranching.Coord

lemma nil (A : Mat 4 4) : pull4 0 A = 0 := by
  simpa using sub_pull4 0 0 A

lemma early_bulk [CurvatureAPI] [ConformalAPI]
    {φ : V 4 → V 4} {a : V 4 → ℝ} {p : V 4}
    (hp : φ p ∈ interior c.r.K)
    (cd : ContDiffAt ℝ ∞ φ p) (ca : ContDiffAt ℝ ∞ a p) (ne : a p ≠ 0)
    (pull : ∀ᶠ q in 𝓝 p, pullback φ c.fill.g q = a q ^ 2 • eta 4) :
    c.fill.d (φ p) = 0 := by
  have body := c.past.in_body hp
  have pos := c.past.valid.positive _ body
  have m := (c.past.regular body.1).1.of_le (show (2:ℕ∞ω) ≤ ∞ from by decide)
  have flat : IsMetricAt 2 (fun _ => eta 4) p :=
    sliced_metric contDiffAt_const (.of_forall fun _ => sliced_eta _)
  have det : (jacmat φ p).det ≠ 0 := by
    have nz : (pullback φ c.fill.g p).det ≠ 0 := by
      rw [pull.self_of_nhds, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ne)) (sliced_eta 4).det_ne
    rw [pullback, det_pull] at nz
    exact fun e => nz (by rw [e]; ring)
  have cd' := cd.of_le (show (2:ℕ∞ω)+1 ≤ ∞ from by decide)
  have we := (m.pullback cd' det).conformal_weyl flat (ca.of_le (by decide)) ne pull
  rw [m.weyl_pullback cd' det, weyl_const, Pi.zero_apply, smul_zero] at we
  have wz : weyl c.fill.g (φ p) = 0 := by
    rw [← pull4_one (weyl _ _), ← Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det),
      pull4_mul, we, nil]
  have nz : φ p ≠ 0 := by
    intro e; have := body.2.1; simp [e] at this
  rw [c.past.divided (interior_subset hp) nz] at wz
  exact (smul_eq_zero.mp wz).resolve_left pos.ne'

lemma early_scri [CurvatureAPI] [ConformalAPI] [UAPI]
    (hc : News.CompactTime c.fill.f) {n} (hn : rad n = 1) :
    ∀ᶠ u in atTop, c.fill.d (c.a (tx u n)) = 0 := by
  have hv := c.past.valid
  obtain ⟨U, φ, a, o, tip, cd, ca, pos, -, info, mark⟩ := UAPI.early hv hc
  let pin (u : ℝ) := tx u⁻¹ (u⁻¹ • n)
  have t : Tendsto pin atTop (𝓝 0) := by
    have h : Continuous (fun v : ℝ => tx v (v • n)) :=
      continuous_id.tx (continuous_id.smul continuous_const)
    simpa only [zero_smul, tx_zero_zero, Function.comp_def, pin] using
      (h.tendsto 0).comp tendsto_inv_atTop_zero
  have ne := (ca.contDiffAt (o.mem_nhds tip)).continuousAt.eventually_ne pos.ne'
  have ht : (0:ℝ) < topTime := by norm_num [topTime]
  filter_upwards [mark, t (o.mem_nhds tip), t.eventually ne, eventually_gt_atTop 0,
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds ht)]
    with u mark hp ne hu (lt : u⁻¹ < topTime)
  have eq : φ (pin u) = _ := mark n hn
  change φ (pin u) = c.a (tx u n) at eq
  rw [← eq]
  obtain ⟨hs, hnz⟩ : φ (pin u) ∈ scri \ {0} :=
    eq.symm ▸ c.parametrizes.bij.mapsTo ((by change rad (sp (tx u n)) = 1; rw [sp_tx, hn]))
  have ca' := (ca.contDiffAt (o.mem_nhds hp)).continuousAt
  have lim := (c.past.cd_d (c.rig.lower hs) hnz).self_of_nhds.continuousAt
  let approach (r : ℝ) := tx r (u⁻¹ • n)
  have tend : Tendsto approach (𝓝[>] u⁻¹) (𝓝 (pin u)) :=
    ((continuous_id.tx continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have tp := (cd.contDiffAt (o.mem_nhds hp)).continuousAt.tendsto.comp tend
  apply tendsto_nhds_unique_of_eventuallyEq (lim.tendsto.comp tp) tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT lt, tend (o.mem_nhds hp),
    tend.eventually (ca'.eventually_ne ne), tp.eventually (c.rig.scri_interior hs)]
      with r hr m an k
  have hi : approach r ∈ inside := by
    refine ⟨?_, hr.2⟩
    unfold approach
    rw [sp_tx, rad_smul, abs_of_pos (inv_pos.mpr hu), hn, mul_one]
    exact hr.1
  have hinside := (info _ ⟨m, hi⟩).1.2
  refine c.early_bulk (k hinside)
    (cd.contDiffAt (o.mem_nhds m)) (ca.contDiffAt (o.mem_nhds m)) an ?_
  have op : IsOpen inside := (isOpen_lt (continuous_rad.comp continuous_sp)
    (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) continuous_const)
  filter_upwards [(o.inter op).mem_nhds ⟨m, hi⟩] with q h using (info _ h).2.1

lemma early [CurvatureAPI] [ConformalAPI] [UAPI]
    (hc : News.CompactTime c.fill.f) {n} (hn : rad n = 1) :
    ∀ᶠ t in atBot, c.fill.d (c.z (polar t 0 n)) = 0 := by
  have lim : Tendsto (fun t => (c.B.off n - c.B.R * c.B.ratio n * t) / c.M)
      atBot atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_le_atBot ((c.B.off n - b * c.M) / (c.B.R * c.B.ratio n))]
      with t ht
    have ht := (le_div_iff₀ (mul_pos c.good.unit (c.good.pos hn))).mp ht
    exact (le_div_iff₀ c.size).mpr (by linarith)
  filter_upwards [lim.eventually (c.early_scri hc (c.good.diffeo.1 hn))] with t ht
  rw [z, cylPt, ang_polar _ zero_lt_two hn, Bridge.send, News.old_tx]
  exact ht

/-! ## Normalize and read -/

def σ (y : Change) := solve (c.collar y)
def normalized (y : Change) := (c.σ y).cap (c.collar y)

namespace Extension

variable {c} {y : Change} (h : c.Extension y)
include h
variable [CurvatureAPI] [Seeley.Theory]

lemma solved {p} (hp : x p = 0) :
    ∀ᶠ q in 𝓝[side] p, Solved ∞ (c.σ y) (c.collar y) q :=
  local_solved hp (h.admissible hp)

lemma center {p} (hp : x p = 0) :
    ∀ᶠ q in 𝓝[side] p, Center ∞ (c.normalized y) q :=
  (h.solved hp).mono fun _ h => h.toCenter

omit [Seeley.Theory] in
lemma seam_eq {n} (hn : rad n = 1) :
    ∀ᶠ q in 𝓝[side] (polar c.v 0 n),
      (c.normalized y).g q = c.sol.cap.g q := by
  have fixed := inactive (x_polar c.v zero_lt_two hn) ((h.seam hn).mono fun _ => And.right)
  filter_upwards [mem_nhdsWithin_of_mem_nhds fixed.eventually_nhds, h.seam hn]
    with q fix e
  have eq : (solve (c.collar y)).map =ᶠ[𝓝 q] id := fix.mono fun _ => And.left
  change (solve (c.collar y)).factor q ^ 2 • pullback _ _ _ = _
  unfold σ
  rw [pullback, fix.self_of_nhds.2, fix.self_of_nhds.1, eq.jacmat_eq,
    jacmat_id, pull_one, one_pow, one_smul, e.1]

omit [Seeley.Theory] in
lemma early_d [ConformalAPI] [UAPI]
    (hc : News.CompactTime c.fill.f) {n} (hn : rad n = 1) :
    ∀ᶠ t in atBot, (c.normalized y).d (polar t 0 n) = 0 := by
  filter_upwards [c.early hc hn] with t ht
  have hp := x_polar t zero_lt_two hn
  simp only [normalized, Change.cap, Cartan.Cap.pull, collar, transfer,
    σ, (solve_fixed hp).1, (h.start (hp.trans_lt zero_lt_two)).mark hp, ht, nil, smul_zero]

lemma tune : Tuned c.B c.M c.ε c.a c.fill (y.map ∘ (c.σ y).map)
    (fun q => (c.σ y).factor q * y.factor ((c.σ y).map q))
    (c.normalized y).g univ := by
  refine ⟨c.good, c.tuned.scale, ?_⟩
  intro p _ hp
  have s := (h.solved hp).self_of_nhdsWithin hp.ge
  have t : Tendsto (c.σ y).map (𝓝[side] p) (𝓝[side] p) := by
    have t := s.chart.continuousAt.tendsto
    rw [(s.fixed hp).1] at t
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨t.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds s.sign]
      with q h e using e.1.mpr h
  refine ⟨⟨s.metric.of_le (by decide), ?_⟩, ?_⟩
  · filter_upwards [h.solved hp, t.eventually (h.ready hp)] with q s r
    exact (s.link r.toSpan rfl).mono bot_le
  · exact .of_forall fun q hq =>
      (congrArg y.map (solve_fixed hq).1).trans ((h.start (hq.trans_lt zero_lt_two)).mark hq)

end Extension
end Transit.World

/-- Continue the calibrated marking along scri, in smooth AP gauge,
with metric agreement near the seam and zero early curvature. -/
public theorem transit [CurvatureAPI] [ConformalAPI] [UAPI] [Seeley.Theory]
    [News.Insignia.API] {k : ℕ} {row : ADS.Star.Row}
    {r : Rig} {a : V 4 → V 4} {fill : Filling}
    {M ε : ℝ} {s : Sol} {B : Bridge} {U : Set ℝ}
    (hr : r.Good) (hM : 0 < M) (hf : fill.Good r a)
    (hs : s.Good k row ε r fill)
    (ht : s.Rigged B M ε a fill U) (hv : s.b.v ∈ U)
    (hc : News.CompactTime fill.f) :
    ∃ c : Cartan.Cap,
      (∀ z, W z = 0 → ∀ᶠ q in 𝓝[side] z, Center ∞ c q) ∧
      (∀ p ∈ cyl, News.Insignia c.g B.scale (B.mark straight) (News.zoomShear M fill.shear) p) ∧
      (∀ n, rad n = 1 → ∀ᶠ q in 𝓝[side] (ap s.b.v 0 n), c.g q = s.cap.g q) ∧
      (∀ n, rad n = 1 → ∀ᶠ t in atBot, c.d (ap t 0 n) = 0) := by
  let c : Transit.World :=
    { rig := hr, size := hM, past := hf, ok := hs, tuned := ht, seam := hv, .. }
  obtain ⟨y, h⟩ := c.extend
  exact ⟨_, fun _ => h.center, fun _ hp => h.tune.insignia hM c.unit hf hp trivial,
    fun _ => h.seam_eq, fun _ => h.early_d hc⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
