module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Profiles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Static double-null metric

Linear algebra of radial DN metrics; identification of the static metric
as a member of this class; coordinate transformations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set Topology Raw
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Raw

variable {p : V 4}

/-! ## Coordinate differentials -/

lemma pull_bil {n k : ℕ} (Φ : V n → V k) (g : V k → Mat k k) (q v w : V n) :
    bil (Coord.pullback Φ g q) v w = bil (g (Φ q)) (fderiv ℝ Φ q v) (fderiv ℝ Φ q w) := by
  rw [Coord.pullback, bil_pull, jacmat_mulVec, jacmat_mulVec]

lemma d_ang (hne : sp p ≠ 0) (v : V 4) :
    fderiv ℝ ang p v =
      (rad (sp p))⁻¹ • (sp v - (ang p ⬝ᵥ sp v) • ang p) :=
  ((da_sp p v).chain (DA.ofDiff (differentiableAt_dir hne) _)).eq.trans (fderiv_dir hne _)

lemma ang_dot (hne : sp p ≠ 0) : ang p ⬝ᵥ ang p = 1 :=
  rad_eq_one.mp (rad_dir hne)

lemma ang_orth (hne : sp p ≠ 0) (v : V 4) : ang p ⬝ᵥ fderiv ℝ ang p v = 0 := by
  rw [d_ang hne, dotProduct_smul, dotProduct_sub, dotProduct_smul, ang_dot hne,
    smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]

lemma rad_t (hne : sp p ≠ 0) : rad (sp p) * Real.exp (Far.t p) = 1 := by
  rw [← Far.exp_neg_t hne, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

lemma dy_dot (hne : sp p ≠ 0) (v : V 4) :
    rad (sp p) * (Far.dy p ⬝ᵥ v) = v 0 + p 0 * (Far.dt p ⬝ᵥ v) := by
  rw [Far.dy_dot hne, ← mul_assoc, rad_t hne, one_mul]

lemma vanish (hne : sp p ≠ 0) {v : V 4} (ht : Far.dt p ⬝ᵥ v = 0)
    (hy : Far.dy p ⬝ᵥ v = 0) (ha : fderiv ℝ ang p v = 0) : v = 0 := by
  have hv : v 0 = 0 := by
    simpa [ht,hy] using (dy_dot hne v).symm
  rw [d_ang hne, ang, dir_sp_dot hne, ht, mul_zero, zero_smul, sub_zero,
    smul_eq_zero] at ha
  rw [← tx_sp v, hv, ha.resolve_left (inv_ne_zero (rad_pos_iff.mpr hne).ne'), tx_zero_zero]

/-- Vertical null vector. -/
def vert : V 4 := Pi.single 0 1

lemma dt_v (hne : sp p ≠ 0) : Far.dt p ⬝ᵥ vert = 0 := by simp [vert, Far.dt_zero hne]

lemma dy_v (hne : sp p ≠ 0) : Far.dy p ⬝ᵥ vert = Real.exp (Far.t p) := by
  simp [vert, Far.dy_zero hne]

lemma da_v (hne : sp p ≠ 0) : fderiv ℝ ang p vert = 0 := by
  rw [d_ang hne, vert, sp_single_zero, dotProduct_zero, zero_smul, sub_zero, smul_zero]

lemma dt_n (hne : sp p ≠ 0) : Far.dt p ⬝ᵥ (-p) = 1 := by
  rw [dotProduct_neg, Far.dt_dot hne, ← rad_sq, neg_div, neg_neg,
    div_self (pow_ne_zero _ (rad_pos_iff.mpr hne).ne')]

lemma dy_n (hne : sp p ≠ 0) : Far.dy p ⬝ᵥ (-p) = 0 := by
  rw [Far.dy_dot hne, dt_n hne, Pi.neg_apply, mul_one, neg_add_cancel, mul_zero]

lemma da_n (hne : sp p ≠ 0) : fderiv ℝ ang p (-p) = 0 := by
  rw [d_ang hne, ang, dir_sp_dot hne, dt_n hne, mul_one, neg_smul, rad_smul_dir,
    sp_neg, sub_self, smul_zero]

/-! ## A class of radial metrics -/

/-- Pointwise radial DN form, with lapse `g` and conformal radius `l`. -/
structure Radial (G : Mat 4 4) (p : V 4) (g l : ℝ) : Prop where
  ne : sp p ≠ 0
  g_pos : 0 < g
  l_pos : 0 < l
  form (v w : V 4) :
    bil G v w = g * rad (sp p) *
      ((Far.dt p ⬝ᵥ v) * (Far.dy p ⬝ᵥ w) + (Far.dy p ⬝ᵥ v) * (Far.dt p ⬝ᵥ w)) +
      l^2 * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w)

namespace Radial

variable {G : Mat 4 4} {g l : ℝ} (hr : Radial G p g l)
include hr

lemma rad_pos : 0 < rad (sp p) := rad_pos_iff.mpr hr.ne

lemma mul_pos' : 0 < g * rad (sp p) := mul_pos hr.g_pos hr.rad_pos

lemma symm : G.IsSymm := by
  refine isSymm_iff_bil.mpr fun v w => ?_
  rw [hr.form, hr.form, dotProduct_comm (fderiv ℝ ang p v)]
  rarith

lemma bil_n (v : V 4) : bil G v (-p) = (g * rad (sp p)) * (Far.dy p ⬝ᵥ v) := by
  rw [hr.form, dt_n hr.ne, dy_n hr.ne, da_n hr.ne, dotProduct_zero]; rarith

lemma bil_v (v : V 4) : bil G v vert = g * (Far.dt p ⬝ᵥ v) := by
  rw [hr.form, dt_v hr.ne, dy_v hr.ne, da_v hr.ne, dotProduct_zero]
  rarith [rad_t hr.ne * (g * (Far.dt p ⬝ᵥ v))]

lemma lorentz : Lorentz G := by
  have hk : SpacelikeKer G (Far.dt p - Far.dy p) := by
    intro v he hv
    rw [sub_dotProduct, sub_eq_zero] at he
    rw [hr.form, he, ← rad_sq]
    by_cases hy : Far.dy p ⬝ᵥ v = 0
    · have ha := mt (vanish hr.ne (he.trans hy) hy) hv
      rw [hy, zero_mul, add_zero, mul_zero, zero_add]
      exact mul_pos (pow_pos hr.l_pos _) (pow_pos (rad_pos_iff.mpr ha) _)
    · apply add_pos_of_pos_of_nonneg _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      exact mul_pos hr.mul_pos' (by rarith [sq_pos_of_ne_zero hy])
  refine hk.lorentz hr.symm ⟨-p - vert, ?_⟩
  rw [bil_sub_right, hr.bil_n, hr.bil_v, dotProduct_sub, dotProduct_sub, dy_n hr.ne,
    dy_v hr.ne, dt_n hr.ne, dt_v hr.ne]
  rarith [rad_t hr.ne * g, hr.g_pos]

lemma raise_t : G⁻¹ *ᵥ Far.dt p = g⁻¹ • vert := by
  apply ext_bil_right hr.lorentz.det_ne
  intro v
  rw [hr.lorentz.bil_raise_right, bil_smul_right, hr.bil_v, inv_mul_cancel_left₀ hr.g_pos.ne']

lemma raise_y : G⁻¹ *ᵥ Far.dy p = (g * rad (sp p))⁻¹ • (-p) := by
  apply ext_bil_right hr.lorentz.det_ne
  intro v
  rw [hr.lorentz.bil_raise_right, bil_smul_right, hr.bil_n,
    inv_mul_cancel_left₀ hr.mul_pos'.ne']

lemma pair : bil G⁻¹ (Far.dt p) (Far.dy p) = (g * rad (sp p))⁻¹ := by
  rw [bil, hr.raise_y, dotProduct_smul, dt_n hr.ne, smul_eq_mul, mul_one]

lemma dn : Far.DN G p where
  toLorentz := hr.lorentz
  sp_ne := hr.ne
  null_t := by rw [bil, hr.raise_t, dotProduct_smul, dt_v hr.ne, smul_zero]
  null_y := by rw [bil, hr.raise_y, dotProduct_smul, dy_n hr.ne, smul_zero]
  pos := by rw [hr.pair]; exact inv_pos.mpr hr.mul_pos'
  null_Y := by
    rw [← bil_single G]
    change bil G vert vert = 0
    rw [hr.bil_v, dt_v hr.ne, mul_zero]

lemma lapse : Far.lapse G p = g := by
  rw [Far.lapse, hr.pair, div_inv_eq_mul]
  rarith [rad_t hr.ne * g]

lemma N : Far.N G p = -p := by
  rw [Far.N, hr.pair, hr.raise_y, smul_smul, inv_inv,
    mul_inv_cancel₀ hr.mul_pos'.ne', one_smul]

end Radial

lemma stereo_ang (b : Bool) (z v : V 4) :
    fderiv ℝ ang (Far.stereo b z) (jacmat (Far.stereo b) z *ᵥ v) =
      fderiv ℝ (sph.param b) (sp (sp z)) (sp (sp v)) := by
  rw [jacmat_mulVec]
  have hl := (DA.ofDiff (Far.differentiableAt_stereo b z) v).chain
    (DA.ofCd (ang_cd (Far.sp_stereo_ne_zero b z)) _)
  have hs : DA (sp z) (sp v) sp (sp (sp v)) := ⟨_, (spCLM 2).hasFDerivAt, rfl⟩
  have hr := ((da_sp z v).chain hs).chain (DA.ofCd (sph.contDiff_param b _).contDiffAt _)
  exact hl.unique hr (Eventually.of_forall fun _ => Far.dir_stereo ..)

lemma stereo_dy (b : Bool) (z v : V 4) :
    rad (sp (Far.stereo b z)) *
      (Far.dy (Far.stereo b z) ⬝ᵥ (jacmat (Far.stereo b) z *ᵥ v)) =
      v 0 + z 0 * v 1 := by
  rw [dy_dot (Far.sp_stereo_ne_zero b z), Far.zero_jac_stereo,
    Far.stereo_zero, Far.dt_jac_stereo]

lemma Radial.stereo {G : Mat 4 4} {g l : ℝ} {b : Bool} {z : V 4}
    (hr : Radial G (Far.stereo b z) g l) :
    let K := pull G (jacmat (Far.stereo b) z)
    Far.Shape K (z 0) ∧
    Far.f K = g ∧
    Far.σ K = (l^2 * sph.factor (sp (sp z))^2) • (1 : Mat 2 2) ∧
    Far.bsh K = 0 := by
  refine Far.shape_of_form hr.g_pos (Matrix.PosDef.one.smul
    (mul_pos (pow_pos hr.l_pos _) (pow_pos (sph.factor_pos _) _))) ?_
  intro v w
  rw [bil_pull, hr.form, stereo_ang, stereo_ang, sph.dot_fderiv_param,
    Far.dt_jac_stereo, Far.dt_jac_stereo, Far.form, smul_zero, smul_zero,
    sub_zero, sub_zero, smul_bil, bil_one]
  rarith [stereo_dy b z v * (g * w 1), stereo_dy b z w * (g * v 1)]

lemma dil_cd (c : ℝ) : ContDiffAt ℝ ∞ (dil c) p :=
  (contDiffAt_apply ..).tx ((contDiffAt_const (c := c)).smul contDiff_sp.contDiffAt)

variable {c : ℝ}

lemma t_dil (hc : 0 < c) (hne : sp p ≠ 0) :
    Far.t (dil c p) = Far.t p - Real.log c := by
  rw [Far.t, Far.t, sp_dil, rad_smul, abs_of_pos hc,
    Real.log_mul hc.ne' (rad_pos_iff.mpr hne).ne']
  rarith

lemma dt_dil (hc : 0 < c) (hne : sp p ≠ 0) (v : V 4) :
    Far.dt (dil c p) ⬝ᵥ fderiv ℝ (dil c) p v = Far.dt p ⬝ᵥ v := by
  have hl := (DA.ofCd (dil_cd c) v).chain (da_t (ne_dil hc.ne' hne) _)
  have hr := ((da_t hne v).sub (.const (Real.log c))).change (sub_zero _)
  exact hl.unique hr ((continuous_sp.continuousAt.eventually_ne hne).mono fun _ h => t_dil hc h)

lemma dy_dil (hc : 0 < c) (hne : sp p ≠ 0) (v : V 4) :
    Far.dy (dil c p) ⬝ᵥ fderiv ℝ (dil c) p v = (Far.dy p ⬝ᵥ v) / c :=
  ((DA.ofCd (dil_cd c) v).chain (da_y (ne_dil hc.ne' hne) _)).unique
    ((da_y hne v).div_const c)
    ((continuous_sp.continuousAt.eventually_ne hne).mono fun _ h => y_dil hc h)

lemma da_dil (hc : 0 < c) (hne : sp p ≠ 0) (v : V 4) :
    fderiv ℝ ang (dil c p) (fderiv ℝ (dil c) p v) = fderiv ℝ ang p v :=
  ((DA.ofCd (dil_cd c) v).chain (DA.ofCd (ang_cd (ne_dil hc.ne' hne)) _)).unique
    (DA.ofCd (ang_cd hne) v) (Eventually.of_forall fun _ => ang_dil hc)

lemma Radial.pull_dil {G G' : Mat 4 4} {g l : ℝ} (hr : Radial G p g l)
    (hc : 0 < c) (hr' : Radial G' (dil c p) g l) :
    pull G' (jacmat (dil c) p) = G := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, jacmat_mulVec, jacmat_mulVec, hr'.form, hr.form,
    dt_dil hc hr.ne, dt_dil hc hr.ne, dy_dil hc hr.ne, dy_dil hc hr.ne,
    da_dil hc hr.ne, da_dil hc hr.ne, sp_dil, rad_smul, abs_of_pos hc]
  rarith [mul_inv_cancel₀ hc.ne' *
    (g * rad (sp p) * ((Far.dt p ⬝ᵥ v) * (Far.dy p ⬝ᵥ w) + (Far.dy p ⬝ᵥ v) * (Far.dt p ⬝ᵥ w)))]

end Raw

/-! ## Application to the static metric -/

variable {p : V 4} {m : ℝ}

lemma dot_tx (t : ℝ) (x : V 3) (v : V 4) :
    tx t x ⬝ᵥ v = t * v 0 + x ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ]
  rfl

lemma dt_dot (hne : sp p ≠ 0) (v : V 4) : dt p ⬝ᵥ v = Far.dt p ⬝ᵥ v := by
  rw [dt, dot_tx, smul_dotProduct, ang, dir_sp_dot hne, smul_eq_mul]
  rarith [mul_inv_cancel₀ (rad_pos_iff.mpr hne).ne' * (Far.dt p ⬝ᵥ v)]

lemma dyScaled_dot (hne : sp p ≠ 0) (v : V 4) :
    dyScaled p ⬝ᵥ v = rad (sp p) * (Far.dy p ⬝ᵥ v) := by
  rw [dyScaled, add_dotProduct, smul_dotProduct, dt_dot hne, dy_dot hne]
  simp

lemma bil_ang (p v w : V 4) :
    bil ((jacmat ang p)ᵀ * jacmat ang p) v w =
      fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w := by
  rw [← jacmat_mulVec, ← jacmat_mulVec, ← bil_one, ← bil_pull, pull, Matrix.mul_one]

lemma Zone.radial (hp : Zone m p) : Radial (h m p) p (lap m p) (L m p) where
  ne := hp.sp_ne
  g_pos := hp.lap_pos
  l_pos := hp.L_pos
  form v w := by
    rw [h, add_bil, smul_bil, smul_bil, add_bil, bil_vecMulVec, bil_vecMulVec,
      dt_dot hp.sp_ne, dt_dot hp.sp_ne, dyScaled_dot hp.sp_ne, dyScaled_dot hp.sp_ne,
      bil_ang]
    rarith

lemma vecMulVec_cd {a b : V 4 → V 4} (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) :
    ContDiffAt ℝ ∞ (fun q => Matrix.vecMulVec (a q) (b q)) p :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hb j)

lemma Zone.h_smooth (hp : Zone m p) : SmoothMass h m p := by
  have hang := ang_cd hp.sp_ne
  have hr := (contDiffAt_rad (k := ∞) hp.sp_ne).comp p contDiff_sp.contDiffAt
  have ht : ContDiffAt ℝ ∞ dt p :=
    contDiffAt_const.tx (((hr.inv hp.outer.rad_pos.ne').neg).smul hang)
  have hy : ContDiffAt ℝ ∞ dyScaled p :=
    contDiffAt_const.add ((contDiffAt_apply _ _ 0 p).smul ht)
  have hj : ContDiffAt ℝ ∞ (jacmat ang) p := hang.jacmat (by simp)
  exact (hp.lap_smooth.smul (.fixed ((vecMulVec_cd ht hy).add (vecMulVec_cd hy ht)))).add
    ((hp.L_smooth.pow 2).smul (.fixed (hj.matrix_transpose.matrix_mul hj)))

lemma Zone.metric (hp : Zone m p) : Coord.IsMetricAt ∞ (h m) p where
  contDiffAt := hp.h_smooth.cd
  eventually_isSymm := hp.eventually.mono fun _ hq => hq.radial.symm
  det_ne := hp.radial.lorentz.det_ne

lemma mkZoneFacts (hp : Zone m p) : ZoneFacts m p where
  h_smooth := hp.h_smooth
  L_smooth := hp.L_smooth
  lap_smooth := hp.lap_smooth
  L_lower := hp.L_bounds.1
  L_upper := hp.L_bounds.2
  L_scri := make_L_scri
  lap_lower := hp.lap_bounds.1
  lap_upper := hp.lap_bounds.2
  bil_h := hp.radial.form
  dn := hp.radial.dn
  lapse := hp.radial.lapse
  N := hp.radial.N
  metric := hp.metric
  pull_dil hc := by
    have hr := ((zone_dil hc).mpr hp).radial
    rw [lap_dil hc, L_dil hc] at hr
    exact hp.radial.pull_dil hc hr

lemma mkStereoFacts {b : Bool} (hp : Zone m (Far.stereo b p)) : StereoFacts m b p := by
  obtain ⟨-,hf,hσ,hb⟩ := hp.radial.stereo
  exact ⟨hσ,hf,hb⟩

/-! ### Bondi form -/

lemma Zone.bil_h (hp : Zone m p) (v w : V 4) :
    bil (h m p) v w = flux m p * (
      fderiv ℝ (ret m ∘ sp) p v * fderiv ℝ Far.y p w +
      fderiv ℝ Far.y p v * fderiv ℝ (ret m ∘ sp) p w) +
      L m p ^ 2 * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w) := by
  rw [hp.radial.form, hp.lap_eq, (hp.outer.da_U v).eq, (hp.outer.da_U w).eq,
    Far.fderiv_y, Far.fderiv_y, flux]
  rarith

lemma Bulk.bondi (hp : Bulk m p) (v w : V 4) :
    let R := r m p
    let dR := fderiv ℝ (r m) p
    let dU := fderiv ℝ (ret m ∘ sp) p
    let dθ := fderiv ℝ ang p
    bil (Far.phys (h m) p) v w =
      -(H m R * dU v * dU w) -
      (dU v * dR w + dR v * dU w) + R^2 * (dθ v ⬝ᵥ dθ w) := by
  dsimp only
  rw [Far.phys, smul_bil, hp.zone.bil_h, Far.fderiv_y, Far.fderiv_y, hp.d_r, hp.d_r,
    show r m p = L m p / Far.y p from rfl]
  rarith

lemma Bulk.lorentz (hp : Bulk m p) : Lorentz (Far.phys (h m) p) :=
  hp.zone.radial.lorentz.smul (sq_pos_of_ne_zero (inv_ne_zero hp.y_ne))

lemma Bulk.metric (hp : Bulk m p) : Coord.IsMetricAt ∞ (Far.phys (h m)) p where
  contDiffAt := (((Far.contDiffAt_y hp.zone.sp_ne).inv hp.y_ne).pow 2).smul hp.zone.h_smooth.cd
  eventually_isSymm := hp.eventually.mono fun _ hq => hq.lorentz.isSymm
  det_ne := hp.lorentz.det_ne

/-! ## The isotropic Cartesian metric -/
namespace Iso

/-- Spatial conformal factor (Yamabe convention). -/
def ψ (m : ℝ) (p : V 4) : ℝ := 1 + A m (rad (sp p))

/-- Static lapse. -/
def lapse (m : ℝ) (p : V 4) : ℝ := (1 - A m (rad (sp p))) / ψ m p

/-- Domain. -/
def Good (m : ℝ) (p : V 4) : Prop := |m| / 2 < rad (sp p)

lemma metric_eq (m : ℝ) (p : V 4) :
    iso m p = Matrix.diagonal (tx (-(lapse m p ^ 2)) (fun _ => ψ m p ^ 4)) := rfl

lemma bil_iso (m : ℝ) (p v w : V 4) :
    bil (iso m p) v w = -(lapse m p ^ 2) * v 0 * w 0 + ψ m p ^ 4 * (sp v ⬝ᵥ sp w) := by
  rw [metric_eq, bil, dotProduct, Fin.sum_univ_succ]
  simp only [Matrix.mulVec_diagonal, tx_zero, tx_succ]
  rw [dotProduct, Finset.mul_sum]
  congr 1
  · rarith
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sp, sp]
  rarith

lemma flat (p : V 4) : iso 0 p = eta 4 := by
  rw [iso, eta]
  congr 1
  ext i
  cases i using Fin.cases <;> simp

lemma scale {c : ℝ} (m : ℝ) (p : V 4) (hc : 0 < c) : iso (c*m) (c • p) = iso m p := by
  simp only [metric_eq, lapse, ψ, sp_smul, rad_smul, abs_of_pos hc, A_scale hc.ne']

lemma symm (m : ℝ) (p : V 4) : (iso m p).IsSymm := Matrix.isSymm_diagonal _

namespace Good

lemma rad_pos (hp : Good m p) : 0 < rad (sp p) :=
  lt_of_le_of_lt (by rarith [abs_nonneg m]) hp

lemma sp_ne (hp : Good m p) : sp p ≠ 0 := rad_pos_iff.mp hp.rad_pos

lemma iso_good (hp : Good m p) : GoodIso m (rad (sp p)) := by
  rw [GoodIso, abs_of_pos hp.rad_pos]
  exact hp

lemma eventually (hp : Good m p) : ∀ᶠ q in 𝓝 p, Good m q :=
  (continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hp)

lemma ψ_pos (hp : Good m p) : 0 < ψ m p := hp.iso_good.plus

lemma lapse_pos (hp : Good m p) : 0 < lapse m p := div_pos hp.iso_good.minus hp.ψ_pos

lemma sliced (hp : Good m p) : Sliced (iso m p) := by
  refine sliced_of_pos (u := Pi.single 0 1) (symm ..) ?_ ?_
  · rw [bil_single, metric_eq, Matrix.diagonal_apply_eq, tx_zero]
    exact neg_neg_of_pos (pow_pos hp.lapse_pos _)
  · intro v h0 hv
    have h : sp v ≠ 0 := fun he => hv (by rw [← tx_sp v, h0, he, tx_zero_zero])
    rw [bil_iso, h0, mul_zero, zero_add, ← rad_sq]
    exact mul_pos (pow_pos hp.ψ_pos _) (pow_pos (rad_pos_iff.mpr h) _)

lemma A_cd (hp : Good m p) :
    ContDiffAt ℝ ∞ (fun q => A q.1 (rad (sp q.2))) (m,p) := by
  have hr : ContDiffAt ℝ ∞ (fun q => rad (sp q.2)) (m,p) :=
    (contDiffAt_rad hp.sp_ne).comp (m,p) (f := fun q => sp q.2) contDiffAt_snd.sp
  exact contDiffAt_fst.div ((contDiffAt_const (c := (2:ℝ))).mul hr)
    (mul_ne_zero (by rarith) hp.rad_pos.ne')

lemma ψ_cd (hp : Good m p) : ContDiffAt ℝ ∞ (Function.uncurry ψ) (m,p) :=
  (contDiffAt_const (c := (1:ℝ))).add hp.A_cd

lemma lapse_cd (hp : Good m p) : ContDiffAt ℝ ∞ (Function.uncurry lapse) (m,p) :=
  ((contDiffAt_const (c := (1:ℝ))).sub hp.A_cd).div hp.ψ_cd hp.ψ_pos.ne'

lemma cd_joint (hp : Good m p) : ContDiffAt ℝ ∞ (Function.uncurry iso) (m,p) := by
  have hd : ContDiffAt ℝ ∞ (fun q =>
      tx (-(lapse q.1 q.2 ^ 2)) (fun _ : Fin 3 => ψ q.1 q.2 ^ 4)) (m,p) :=
    (hp.lapse_cd.pow 2).neg.tx (contDiffAt_pi.mpr fun _ => hp.ψ_cd.pow 4)
  refine contDiffAt_matrix.mpr fun i j => ?_
  simp only [Function.uncurry, metric_eq, Matrix.diagonal_apply]
  split_ifs
  · exact contDiffAt_pi.mp hd i
  · exact contDiffAt_const

lemma metric (hp : Good m p) : Coord.IsMetricAt ∞ (iso m) p where
  contDiffAt := hp.cd_joint.comp p (f := fun q => (m,q)) (contDiffAt_const.prodMk contDiffAt_id)
  eventually_isSymm := Eventually.of_forall (symm _)
  det_ne := hp.sliced.toLorentz.det_ne

end Good
end Iso

/-! ## Physical isometry

Beyond Scri the signed-radius formulas identify an isotropic chart
with **opposite** mass parameter.
-/

def isoMass (m : ℝ) (p : V 4) : ℝ := if 0 < p 0 then m else -m

namespace Bulk

lemma isoMass_eventually (hp : Bulk m p) : ∀ᶠ q in 𝓝 p, isoMass m q = isoMass m p := by
  rcases lt_or_gt_of_ne hp.2 with h|h
  · exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)).mono fun q hq =>
      (ite_eq_right (not_lt_of_ge hq.le)).trans (ite_eq_right (not_lt_of_ge h.le)).symm
  · exact ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h)).mono fun q hq =>
      (ite_eq_left hq).trans (ite_eq_left h).symm

lemma good_Ξ (hp : Bulk m p) : Iso.Good (isoMass m p) (Ξ m p) := by
  have he : |isoMass m p| = |m| := by unfold isoMass; split; rfl; exact abs_neg _
  rw [Iso.Good, he, hp.Ξ_rad]
  exact hp.iso_good

lemma A_Ξ (hp : Bulk m p) :
    A (isoMass m p) (rad (sp (Ξ m p))) = A m (isRad m p) := by
  rw [hp.Ξ_rad, isoMass]
  split
  next h => rw [abs_of_pos (show 0 < isRad m p from isoRadius_pos (hp.zone.r_pos h))]
  next h =>
    have hy : Far.y p < 0 := lt_of_le_of_ne (not_lt.mp (mt Far.y_pos.mp h)) hp.y_ne
    have hr : r m p < 0 := div_neg_of_pos_of_neg hp.zone.L_pos hy
    have hi : isRad m p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg _)
    rw [abs_of_nonpos hi, A, A, mul_neg, neg_div_neg_eq]

lemma lapse_Ξ (hp : Bulk m p) :
    Iso.lapse (isoMass m p) (Ξ m p)^2 = H m (r m p) := by
  rw [Iso.lapse, Iso.ψ, hp.A_Ξ, ← hp.iso_areal]
  exact hp.iso_good.H_areal.symm

lemma ψ_rad_Ξ (hp : Bulk m p) :
    Iso.ψ (isoMass m p) (Ξ m p)^4 * isRad m p ^ 2 = r m p ^ 2 := by
  rw [Iso.ψ, hp.A_Ξ, ← hp.iso_areal, areal_eq]; rarith

lemma ψ_dr_Ξ (hp : Bulk m p) :
    Iso.ψ (isoMass m p) (Ξ m p)^4 =
      (H m (r m p))⁻¹ * (1 - A m (isRad m p)^2)^2 := by
  rw [Iso.ψ, hp.A_Ξ, ← hp.iso_areal, hp.iso_good.H_areal, div_pow, inv_div,
    div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hp.iso_good.minus.ne')]
  rarith

lemma ψ_sp_Ξ (hp : Bulk m p) (v w : V 4) :
    Iso.ψ (isoMass m p) (Ξ m p)^4 *
      (sp (fderiv ℝ (Ξ m) p v) ⬝ᵥ sp (fderiv ℝ (Ξ m) p w)) =
    r m p ^ 2 * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w) +
      (H m (r m p))⁻¹ * fderiv ℝ (r m) p v * fderiv ℝ (r m) p w := by
  rw [hp.d_Ξ, hp.d_Ξ, sp_tx, sp_tx, hp.d_iso, hp.d_iso]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_comm (fderiv ℝ ang p v) (ang p),
    ang_dot hp.zone.sp_ne, ang_orth hp.zone.sp_ne, smul_eq_mul]
  rarith [hp.ψ_rad_Ξ * (fderiv ℝ ang p v ⬝ᵥ fderiv ℝ ang p w),
    hp.ψ_dr_Ξ * (fderiv ℝ (isRad m) p v * fderiv ℝ (isRad m) p w)]

lemma pull_Ξ (hp : Bulk m p) :
    Coord.pullback (Ξ m) (iso (isoMass m p)) p = Far.phys (h m) p := by
  refine bil_ext fun v w => ?_
  rw [pull_bil, Iso.bil_iso, hp.lapse_Ξ, hp.ψ_sp_Ξ,
    hp.d_Ξ, hp.d_Ξ, tx_zero, tx_zero, hp.bondi]
  let dR := fderiv ℝ (r m) p
  let dU := fderiv ℝ (ret m ∘ sp) p
  rarith [mul_inv_cancel₀ hp.r_good.pos.ne' *
    (dR v * dU w + dU v * dR w + (H m (r m p))⁻¹ * dR v * dR w)]

lemma pull_Ξ_germ (hp : Bulk m p) :
    Coord.pullback (Ξ m) (iso (isoMass m p)) =ᶠ[𝓝 p] Far.phys (h m) := by
  filter_upwards [hp.eventually, hp.isoMass_eventually] with q hq he
  rw [← he, hq.pull_Ξ]

lemma det_Ξ (hp : Bulk m p) : (jacmat (Ξ m) p).det ≠ 0 := by
  have hh := hp.metric.det_ne
  rw [← hp.pull_Ξ] at hh
  exact (pull_det_ne_iff.mp hh).2

end Bulk

lemma mkInteriorFacts (hp : Zone m p) (h0 : 0 < p 0) : InteriorFacts m p := by
  have hb : Bulk m p := ⟨hp, h0.ne'⟩
  have he : isoMass m p = m := ite_eq_left h0
  exact {
    r_lower := hp.r_lower h0
    r_smooth := hb.r_smooth
    star_r := hb.star_r
    Ξ_smooth := hb.Ξ_smooth
    Ξ_radius := hb.Ξ_radius
    Ξ_det := hb.det_Ξ
    Ξ_neg := hb.Ξ_neg
    Ξ_dil := hb.Ξ_dil
    pull_Ξ := by simpa only [he] using hb.pull_Ξ
    bondi := hb.bondi
  }

/-! ## The bending function and temporal coordinate -/

variable {x : V 3} {R : ℝ}

namespace Raw

lemma lat_cd : ContDiff ℝ ∞ lat :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma lat_zero {a : ℝ} (ha : a ≤ 1/4) : lat a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rarith [ha])

lemma lat_one {a : ℝ} (ha : 1/2 ≤ a) : lat a = 1 :=
  Real.smoothTransition.one_of_one_le (by rarith [ha])

lemma lat_nonneg (a : ℝ) : 0 ≤ lat a := Real.smoothTransition.nonneg _

lemma lat_le (a : ℝ) : lat a ≤ 1 := Real.smoothTransition.le_one _

lemma lat_mono : Monotone lat :=
  fun _ _ h => Real.smoothTransition.monotone (by rarith [h])

/-- Bend function at ratio `a = R/ρ` and horizontal height `b`. -/
def mix (a b : ℝ) := lat a * b + (1 - lat a) * (a - 1/10)

lemma mix_zero {a b : ℝ} (ha : a ≤ 1/4) : mix a b = a - 1/10 := by
  rw [mix, lat_zero ha]; rarith

lemma mix_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : -(1/10) ≤ mix a b := by
  unfold mix
  rarith [lat_nonneg a * hb, lat_nonneg a, lat_le a * ha]

lemma mix_le {a b : ℝ} (hb : 19/10 < b) : mix a b ≤ b := by
  unfold mix
  rcases le_total (1/2) a with ha|ha
  · rw [lat_one ha]; rarith
  have hh : a - 1/10 ≤ b := by rarith [ha,hb]
  rarith [lat_le a * hh]

private lemma interp_pos {x y : ℝ} (a : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < lat a * x + (1 - lat a) * y := by
  rcases (lat_nonneg a).eq_or_lt with h|h
  · rw [← h]; rarith [hy]
  · rarith [h * hx, lat_le a * hy]

lemma mix_pos {a b : ℝ} (hb : 0 < b) : 0 < mix a b ↔ 1/10 < a := by
  refine ⟨fun h => ?_, fun ha => interp_pos _ hb (sub_pos.mpr ha)⟩
  rcases le_total a (1/4) with ha|ha
  · rwa [mix_zero ha, sub_pos] at h
  · rarith [ha]

lemma mix_nonneg {a b : ℝ} (hb : 0 < b) : 0 ≤ mix a b ↔ 1/10 ≤ a := by
  rcases le_total a (1/4) with ha|ha
  · rw [mix_zero ha, sub_nonneg]
  · have h : 1/10 < a := by rarith [ha]
    exact iff_of_true ((mix_pos hb).mpr h).le h.le

def mixD (a b d : ℝ) :=
  lat a * d + (1 - lat a) * a + deriv lat a * a * (b - (a - 1/10))

lemma mixD_pos {a b d Y : ℝ} (ha : 0 < a) (hb : 19/10 < b) (hd : 0 < b + d)
    (hy : 0 ≤ Y) (hm : mix a b ≤ Y) : 0 < mixD a b d + Y := by
  have h : 0 ≤ deriv lat a * a * (b - (a - 1/10)) := by
    rcases le_or_gt a (1/2) with hl|hl
    · exact mul_nonneg (mul_nonneg lat_mono.deriv_nonneg ha.le) (by rarith [hb,hl])
    · have he : lat =ᶠ[𝓝 a] fun _ => 1 := (lt_mem_nhds hl).mono fun _ hx => lat_one hx.le
      rw [he.deriv_eq, deriv_const]; rarith
  unfold mixD
  rcases le_total a (1/4) with hl|hl
  · rw [lat_zero hl]; rarith [h,ha,hy]
  · unfold mix at hm
    rarith [hm,h,interp_pos a hd (show 0 < (a - 1/10) + a by rarith [hl])]

end Raw

lemma B_mix : B m R x = mix (R / rad x) (F m x) := rfl

namespace Outer

lemma bottom_cd (hx : Outer m x) : ContDiffAt ℝ ∞ (bottom m) x :=
  hx.F_smooth.cd.tx contDiffAt_id

lemma B_cd (hx : Outer m x) (R : ℝ) : ContDiffAt ℝ ∞ (B m R) x := by
  have ha := (contDiffAt_const (c := R)).div hx.rad_smooth.cd hx.rad_pos.ne'
  have hl := lat_cd.contDiffAt.comp x ha
  exact (hl.mul hx.F_smooth.cd).add
    (((contDiffAt_const (c := (1:ℝ))).sub hl).mul (ha.sub contDiffAt_const))

lemma B_lower (hx : Outer m x) (hR : 0 ≤ R) : -(1/10) ≤ B m R x :=
  mix_lower (div_nonneg hR hx.rad_pos.le) hx.F_pos.le

lemma B_le_F (hx : Outer m x) (R : ℝ) : B m R x ≤ F m x :=
  mix_le hx.F_bounds.1

end Outer

lemma mkOuterFacts (hx : Outer m x) : OuterFacts m x where
  F_smooth := hx.F_smooth
  F_lower := hx.F_bounds.1
  F_upper := hx.F_bounds.2
  bottom_zone := hx.bottom_zone
  bottom_cd := hx.bottom_cd
  B_cd := hx.B_cd
  B_lower := hx.B_lower
  B_le_F := hx.B_le_F
  B_pos R := by
    rw [B_mix, mix_pos hx.F_pos, lt_div_iff₀ hx.rad_pos]
    constructor <;> intro h <;> rarith [h]
  B_nonneg R := by
    rw [B_mix, mix_nonneg hx.F_pos, le_div_iff₀ hx.rad_pos]
    constructor <;> intro h <;> rarith [h]
  bend_zone {R} hR := by
    rw [Zone, sp_bend, bend_zero, sp_tx, tx_zero, sub_zero]
    exact ⟨hx, by rarith [hx.B_lower hR], by rarith [hx.B_le_F R, hx.F_bounds.2]⟩
  ret_smooth := hx.ret_smooth
  starF := hx.starF
  d_ret v := (hx.da_ret v).eq
  d_F := hx.d_F

namespace Outer

lemma bend_cd (hp : Outer m (sp p)) (R : ℝ) : ContDiffAt ℝ ∞ (bend m R) p :=
  (((hp.B_cd R).comp p contDiff_sp.contDiffAt).sub (contDiffAt_apply ..)).tx
    contDiff_sp.contDiffAt

lemma bend_inv (hp : Outer m (sp p)) (R : ℝ) :
    jacmat (bend m R) (bend m R p) * jacmat (bend m R) p = 1 := by
  have h : Outer m (sp (bend m R p)) := by rw [sp_bend]; exact hp
  rw [← jacmat_comp ((h.bend_cd R).differentiableAt (by simp))
      ((hp.bend_cd R).differentiableAt (by simp)),
    show bend m R ∘ bend m R = id by funext q; exact bend_bend .., jacmat_id]

lemma bend_det (hp : Outer m (sp p)) (R : ℝ) : (jacmat (bend m R) p).det ≠ 0 := by
  intro e
  have h := congrArg Matrix.det (hp.bend_inv R)
  rw [Matrix.det_mul, e, mul_zero, Matrix.det_one] at h
  exact zero_ne_one h

def FD (m : ℝ) (x : V 3) : ℝ :=
  alpha (z m x) * F m x ^ 2 * (1 - z m x * F m x) / 2 - F m x

lemma F_FD_pos (hx : Outer m x) : 0 < F m x + FD m x := by
  rw [FD, ← H_F, add_sub_cancel]
  exact div_pos (mul_pos (mul_pos hx.alpha_pos (pow_pos hx.F_pos _)) hx.Fgood.pos)
    (by rarith)

lemma da_F (hp : Outer m (sp p)) (v : V 4) :
    DA p v (F m ∘ sp) (FD m (sp p) * (Far.dt p ⬝ᵥ v)) := by
  refine ((da_sp p v).chain (DA.ofCd hp.F_smooth.cd _)).change ?_
  rw [hp.d_F, dir_sp_dot hp.ne_zero, neg_mul, neg_neg, FD]
  rw [mul_comm (rad (sp p)), mul_div_cancel_right₀ _ hp.rad_pos.ne']

lemma da_ratio (hp : Outer m (sp p)) (R : ℝ) (v : V 4) :
    DA p v (fun q => R / rad (sp q)) ((R / rad (sp p)) * (Far.dt p ⬝ᵥ v)) := by
  refine ((DA.const R).div (da_rho hp.ne_zero v) hp.rad_pos.ne').change ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  rarith [mul_inv_cancel₀ hp.rad_pos.ne' * (R * (rad (sp p))⁻¹ * (Far.dt p ⬝ᵥ v))]

def BD (m R : ℝ) (x : V 3) : ℝ :=
  mixD (R / rad x) (F m x) (FD m x)

lemma da_B (hp : Outer m (sp p)) (R : ℝ) (v : V 4) :
    DA p v (B m R ∘ sp) (BD m R (sp p) * (Far.dt p ⬝ᵥ v)) := by
  have ha := hp.da_ratio R v
  have hl := ha.unary (lat_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
  refine ((hl.mul (hp.da_F v)).add
    (((DA.const 1).sub hl).mul (ha.sub (.const (1/10))))).change ?_
  simp only [BD, mixD, Function.comp_apply]
  rarith

lemma da_bend (hp : Outer m (sp p)) (R : ℝ) (v : V 4) :
    DA p v (bend m R) (tx (BD m R (sp p) * (Far.dt p ⬝ᵥ v) - v 0) (sp v)) :=
  ((hp.da_B R v).sub (da_zero p v)).tx' (da_sp p v)

lemma d_bend (hp : Outer m (sp p)) (hR : 0 < R) (h0 : 0 ≤ p 0)
    (hB : B m R (sp p) ≤ p 0) :
    ∃ a > (0:ℝ), jacmat (bend m R) p 0 = a • Far.dt p - rad (sp p) • Far.dy p := by
  let a := BD m R (sp p) + p 0
  have ha : 0 < a := mixD_pos (div_pos hR hp.rad_pos) hp.F_bounds.1 hp.F_FD_pos h0 hB
  refine ⟨a, ha, ?_⟩
  have h (v : V 4) : jacmat (bend m R) p 0 ⬝ᵥ v =
      (a • Far.dt p - rad (sp p) • Far.dy p) ⬝ᵥ v := by
    change (jacmat _ p *ᵥ v) 0 = _
    rw [jacmat_mulVec, (hp.da_bend R v).eq, tx_zero, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, dy_dot hp.ne_zero]
    unfold a; rarith
  ext i
  simpa using h (Pi.single i 1)

end Outer

lemma sliced_pull_dn {G J K : Mat 4 4} {a b : ℝ} (hd : Far.DN G p)
    (hj : J.det ≠ 0) (hk : K * J = 1) (ha : 0 < a) (hb : 0 < b)
    (he : K 0 = a • Far.dt p - b • Far.dy p) :
    Sliced (pull G J) := by
  have h : K 0 = Kᵀ *ᵥ Pi.single 0 1 := by rw [Matrix.mulVec_single_one]; rfl
  have h0 : Pi.single 0 1 = Jᵀ *ᵥ K 0 := by
    rw [h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hk,
      Matrix.transpose_one, Matrix.one_mulVec]
  refine ⟨hd.toLorentz.pull hj, ?_⟩
  rw [← bil_single (pull G J)⁻¹, h0, bil_inv_pull _ hj, he]
  simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, hd.null_t, hd.null_y,
    hd.toLorentz.inv.bil_comm (Far.dy p) (Far.dt p)]
  rarith [ha * hb * hd.pos]

lemma make_sliced_bend (hp : Zone m (bend m R p))
    (hR : 0 < R) (h0 : 0 ≤ bend m R p 0) (hp0 : p 0 ≤ 0) :
    Sliced (Coord.pullback (bend m R) (h m) p) := by
  have hx : Outer m (sp p) := by simpa using hp.outer
  obtain ⟨a,ha,he⟩ := hp.outer.d_bend hR h0 (by rw [sp_bend, bend_zero]; rarith [hp0])
  exact sliced_pull_dn hp.radial.dn (hx.bend_det R) (hx.bend_inv R) ha hp.outer.rad_pos he

/-! ## Bottom data

It is useful to verify the vanishing second form with any, not
necessarily unit, normal as well as identifying the data in the specific
coordinates. The former transports directly through an isometric chart
change.
-/

open Coord

structure BottomOK (m : ℝ) (g : V 4 → Mat 4 4) (ι : V 3 → V 4) (x : V 3) : Prop where
  first : pullback ι g x = (Data.schwarzschild m).h x
  second (v : V 4) :
    (jacmat ι x)ᵀ *ᵥ (g (ι x) *ᵥ v) = 0 → Coord.second g ι x v = 0

namespace BottomOK

variable [SecondAPI] {g g' : V 4 → Mat 4 4} {ι ι' : V 3 → V 4}

lemma congr (h : BottomOK m g ι x) (he : ι' =ᶠ[𝓝 x] ι) : BottomOK m g ι' x where
  first := by
    rw [← h.first, pullback, pullback, he.eq_of_nhds, he.jacmat_eq]
  second v := by
    rw [he.eq_of_nhds, he.jacmat_eq, second_congr EventuallyEq.rfl he]
    exact h.second v

lemma of_isometry {Φ : V 4 → V 4} (h : BottomOK m g' (Φ ∘ ι) x)
    (hg' : Coord.IsMetricAt ∞ g' (Φ (ι x)))
    (hi : ContDiffAt ℝ ∞ ι x) (hp : ContDiffAt ℝ ∞ Φ (ι x))
    (hd : (jacmat Φ (ι x)).det ≠ 0)
    (he : g =ᶠ[𝓝 (ι x)] pullback Φ g') : BottomOK m g ι x := by
  have hj := jacmat_comp (hp.differentiableAt (by simp)) (hi.differentiableAt (by simp))
  constructor
  · rw [← h.first, pullback, pullback, hj, pull_mul, he.eq_of_nhds]
    rfl
  · intro v hv
    rw [← second_postcomp (hg'.of_le (by decide)) (hi.of_le (by decide))
      (hp.of_le (by decide)) hd he]
    apply h.second
    rw [hj, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    rw [he.eq_of_nhds, pullback, pull_mulVec] at hv
    exact hv

lemma sliceData {t : ℝ} (h : BottomOK m g (tx t) x) (hs : Sliced (g (tx t x))) :
    Coord.sliceData g t x = Data.schwarzschild m x := by
  rw [Coord.sliceData, ← slice_pullback, h.first, h.second]
  · rfl
  · rw [hs.lower_sliceNormal, transpose_jacmat_tx_mulVec, sp_smul,
      sp_single_zero, smul_zero]

end BottomOK

namespace Iso

def mirror (t : ℝ) (p : V 4) : V 4 := tx (2*t - p 0) (sp p)

lemma mirror_slice (t : ℝ) : mirror t ∘ tx t = tx t := by
  funext x
  rw [Function.comp_apply, mirror, sp_tx, tx_zero, show 2*t - t = t by rarith]

lemma mirror_cd (t : ℝ) : ContDiffAt ℝ ∞ (mirror t) p :=
  (contDiffAt_const.sub (contDiffAt_apply ..)).tx contDiff_sp.contDiffAt

lemma mirror_jac (t : ℝ) (p v : V 4) :
    jacmat (mirror t) p *ᵥ v = tx (-v 0) (sp v) := by
  rw [jacmat_mulVec]
  have he := (((DA.const (2*t)).sub (da_zero p v)).tx' (da_sp p v)).eq
  rw [zero_sub] at he
  exact he

lemma mirror_iso (m t : ℝ) : iso m = pullback (mirror t) (iso m) := by
  funext p
  have hg : iso m (mirror t p) = iso m p := by rw [iso, iso, mirror, sp_tx]
  refine bil_ext fun v w => ?_
  rw [pullback, bil_pull, hg, mirror_jac, mirror_jac, bil_iso, bil_iso,
    tx_zero, tx_zero, sp_tx, sp_tx]
  rarith

lemma normal_sp (hp : Good m p) (v : V 4) (hv : sp (iso m p *ᵥ v) = 0) : sp v = 0 := by
  rw [metric_eq] at hv
  ext i
  have he := congrFun hv i
  rw [sp_apply, Matrix.mulVec_diagonal, tx_succ] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hp.ψ_pos.ne')

lemma bottom_ok [SecondAPI] {t : ℝ} (hp : Good m (tx t x)) :
    BottomOK m (iso m) (tx t) x := by
  constructor
  · refine bil_ext fun v w => ?_
    rw [pullback, bil_pull, jacmat_tx_mulVec, jacmat_tx_mulVec, bil_iso, tx_zero,
      tx_zero, sp_tx, sp_tx, mul_zero, zero_add, ψ, A, sp_tx]
    simp only [Data.h, Data.schwarzschild, smul_bil, bil_one]
  intro v hv
  have hcd : ContDiffAt ℝ 2 (tx t) x := contDiffAt_const.tx contDiffAt_id
  have he : Good m (mirror t (tx t x)) := by
    change Good m ((mirror t ∘ tx t) x)
    rwa [mirror_slice]
  have hi := hp.metric.det_ne
  rw [mirror_iso m t] at hi
  have h := second_postcomp (he.metric.of_le (by decide)) hcd
    ((mirror_cd t).of_le (by decide)) (pull_det_ne_iff.mp hi).2
    (EventuallyEq.of_eq (mirror_iso m t)) v
  rw [transpose_jacmat_tx_mulVec] at hv
  have hs := normal_sp hp v hv
  have hn : tx (-v 0) (sp v) = -v := by
    calc
      _ = tx (-v 0) (-(sp v)) := by rw [hs, neg_zero]
      _ = -v := by rw [tx_neg, tx_sp]
  rw [mirror_slice, mirror_jac, hn] at h
  ext i j
  have hh := congrArg (fun M => M i j) h
  simp only [second, Matrix.of_apply, bil_neg_left, Matrix.zero_apply] at hh ⊢
  rarith [hh]

lemma slice_data [SecondAPI] (hp : Good m p) :
    sliceData (iso m) (p 0) (sp p) = Data.schwarzschild m (sp p) := by
  have h : Good m (tx (p 0) (sp p)) := by rwa [tx_sp]
  exact (bottom_ok h).sliceData h.sliced

end Iso

lemma Outer.bottom_ok [SecondAPI] (hx : Outer m x) :
    BottomOK m (Far.phys (h m)) (bottom m) x := by
  have hb := hx.bottom_bulk
  have he : isoMass m (bottom m x) = m := ite_eq_left hx.F_pos
  have hg := hb.good_Ξ
  have hi := hb.pull_Ξ_germ
  rw [he] at hg hi
  refine BottomOK.of_isometry ?_ hg.metric hx.bottom_cd hb.Ξ_smooth.cd hb.det_Ξ hi.symm
  rw [hx.Ξ_bottom] at hg
  exact (Iso.bottom_ok hg).congr (hx.eventually.mono fun _ h => h.Ξ_bottom)

lemma Outer.slice_data [SecondAPI] (hx : Outer m x) (hr : rad x < 2 * R) :
    sliceData (pullback (bend m R) (Far.phys (h m))) 0 x = Data.schwarzschild m x := by
  have hR : 0 < R := by rarith [hr,hx.rad_pos]
  have he : bend m R ∘ tx 0 =ᶠ[𝓝 x] bottom m := by
    filter_upwards [hx.eventually, continuous_rad.continuousAt.eventually (gt_mem_nhds hr)]
      with y hy hyr
    rw [Function.comp_apply, bend, sp_tx, tx_zero, sub_zero, B_eq_F hy.rad_pos hyr.le]
    rfl
  have hp : bend m R (tx 0 x) = bottom m x := he.eq_of_nhds
  have hg : Bulk m (bend m R (tx 0 x)) := hp.symm ▸ hx.bottom_bulk
  have hs := make_sliced_bend hg.zone hR
    (by rw [hp]; exact hx.F_pos.le) (by rw [tx_zero])
  have hi : Outer m (sp (tx 0 x)) := by rwa [sp_tx]
  have hcd : ContDiffAt ℝ ∞ (tx 0) x := contDiffAt_const.tx contDiffAt_id
  refine ((hx.bottom_ok.congr he).of_isometry hg.metric hcd
    (hi.bend_cd R) (hi.bend_det R) EventuallyEq.rfl).sliceData ?_
  rw [pullback, Far.phys, smul_pull]
  exact hs.smul (sq_pos_of_ne_zero (inv_ne_zero hg.y_ne))

lemma mkBottomFacts [SecondAPI] (hx : Outer m x) : BottomFacts m x where
  Ξ_bottom := hx.Ξ_bottom
  r_bottom := hx.r_bottom
  pull_bottom := hx.bottom_ok.first
  second := hx.bottom_ok.second
  sliceData := hx.slice_data

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
