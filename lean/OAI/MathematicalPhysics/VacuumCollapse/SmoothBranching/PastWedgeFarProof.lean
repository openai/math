module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge.WedgeGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Far references from static ends

Uniform bounds in logarithmic patches by scaling. For the trace condition:
in stereo wedge coordinates the angular block of Hess(y) is half
the derivative of the angular metric along grad(y), computed by
differentiating the areal radius. Conformal change and physical vacuum
then give

```
trS = (1 - 2 m y) / L .
```

Continuity gives also the Scri value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

section
open SmoothBranching.Extensions
open scoped RealArith
open _root_.Set _root_.Filter Topology Far Static.Raw
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## The regular uniform bounds -/

namespace Far

structure Checked (h : ℝ → V 4 → Mat 4 4) (m : ℝ) (p : V 4) : Prop where
  smooth : Static.SmoothMass h m p
  metric : Coord.IsMetricAt ∞ (h m) p
  radial : ∃ g l, Radial (h m p) p g l ∧ (p 0 = 0 → l = 1)
  vacuum : 0 < p 0 → Coord.ricci (phys (h m)) p = 0
  boundary : p 0 = 0 → Coord.weyl (h m) p = 0
  scales {c : ℝ} : 0 < c → Coord.pullback (Static.dil c) (h (c*m)) =ᶠ[𝓝 p] h m

variable {h : ℝ → V 4 → Mat 4 4} {m : ℝ} {b : Bool} {z : V 4}

lemma Checked.dn {p} (hp : Checked h m p) : DN (h m p) p :=
  let ⟨_,_,hr,_⟩ := hp.radial; hr.dn

/-- Bill for far reference bounds on a patch. -/
def cost (k : ℕ) (K : V 4 → Mat 4 4) (z : V 4) : ℝ :=
  max (jnorm k K z) (max (σ (K z)).det⁻¹ (f (K z))⁻¹)

namespace Checked

variable (hp : Checked h m (stereo b z))
include hp

lemma shape : Shape (localMetric b (h m) z) (z 0) :=
  let ⟨_,_,hr,_⟩ := hp.radial; hr.stereo.1

lemma det_pos : 0 < (σ (localMetric b (h m) z)).det := by
  obtain ⟨_,_,hr,_⟩ := hp.radial
  rw [localMetric, Coord.pullback, hr.stereo.2.2.1, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_pos (mul_pos (pow_pos hr.l_pos _) (pow_pos (sph.factor_pos _) _)) _

lemma bounds [CurvatureAPI] {k : ℕ} {C : ℝ} (hc : 0 < C)
    (hle : cost k (localMetric b (h m)) z ≤ C) :
    RefBoundsAt k (localMetric b (h m)) z C := by
  obtain ⟨hj,hd,hf⟩ := show _ ∧ _ ∧ _ from
    ⟨(max_le_iff.mp hle).1, max_le_iff.mp (max_le_iff.mp hle).2⟩
  obtain ⟨g,l,hr,hl⟩ := hp.radial
  refine ⟨hj, (inv_le_comm₀ hc hp.det_pos).mpr hd,
    (inv_le_comm₀ hc hp.shape.f_pos).mpr hf, fun _ => hr.stereo.2.2.2, fun hy => ?_, fun hy => ?_⟩
  · exact hr.stereo.2.2.1.trans (by rw [hl hy, one_pow, one_mul])
  · rw [localMetric, (hp.metric.of_le (by decide)).weyl_pullback
      (contDiff_stereo b).contDiffAt (det_stereo_ne b z), hp.boundary hy]
    ext; simp [pull4, eval4]

lemma cost_continuous (k : ℕ) :
    ContinuousAt (fun p => cost k (localMetric b (h p.1)) p.2) (m,z) := by
  have hs := (contDiff_stereo (k := ∞) b).contDiffAt (x := z)
  have ht : Static.SmoothMass (fun m => localMetric b (h m)) m z :=
    (((Static.SmoothMass.fixed hs).andThen hp.smooth).prodMk
      (.fixed (hs.jacmat (by decide)))).map
      (fun t => pull t.1 t.2)
      ((contDiffAt_snd.matrix_transpose.matrix_mul contDiffAt_fst).matrix_mul contDiffAt_snd)
  have hc : ContinuousAt (fun p => localMetric b (h p.1) p.2) (m,z) := ht.tendsto
  refine ContinuousAt.sup ?_ (((hc.matrix_submatrix _ _).matrix_det.inv₀ hp.det_pos.ne').sup
    ((hc.matrix_elem 0 1).inv₀ hp.shape.f_pos.ne'))
  rw [ContinuousAt, nhds_prod_eq]
  exact ht.tends.tendsto_jnorm (WithTop.coe_le_coe.mpr le_top)

lemma normalize (k : ℕ) :
    cost k (localMetric b (h m)) z =
      cost k (localMetric b (h (Real.exp (z 1) * m))) (z + tx 0 (tx (-z 1) 0)) := by
  let a : V 4 := tx 0 (tx (-z 1) 0)
  let c := Real.exp (z 1)
  have eq : Static.dil c ∘ stereo b = fun w => stereo b (w + a) := by
    ext1 w
    simp only [Function.comp_apply, stereo, Static.dil_tx, a, sp_add, sp_tx, add_zero,
      Pi.add_apply, tx_zero]
    rw [smul_smul, show (tx 0 (tx (-z 1) 0) : V 4) 1 = -z 1 from rfl,
      ← Real.exp_add, neg_add, neg_neg, add_comm (-w 1)]
  have he : localMetric b (h m) =ᶠ[𝓝 z] (fun w => localMetric b (h (c*m)) (w + a)) := by
    filter_upwards [(differentiableAt_stereo b z).continuousAt.eventually
      (hp.scales (Real.exp_pos (z 1)))] with w hw
    calc
      _ = Coord.pullback (stereo b) (Coord.pullback (Static.dil c) (h (c*m))) w :=
        congrArg (fun u => pull u (jacmat (stereo b) w)) hw.symm
      _ = _ := by
        rw [← Coord.pullback_comp ((dil_cd c).differentiableAt (by decide))
          (differentiableAt_stereo b w), eq, localMetric]
        simp only [Coord.pullback, jacmat, pd, fderiv_comp_add_right]
  rw [cost, cost, jnorm_congr he, jnorm_comp_add_right, he.self_of_nhds]

end Checked

/-- Scale-invariant hypotheses for packaging a regular reference strip. -/
structure Family (h : ℝ → V 4 → Mat 4 4) (A Y : ℝ) : Prop where
  nonneg : 0 ≤ A
  ok {m p} : 0 ≤ m → A * m < rad (sp p) → p 0 ∈ Icc 0 Y → Checked h m p

variable {A Y T : ℝ} [CurvatureAPI]

lemma Family.bounds (hf : Family h A Y) (hm : 0 ≤ m) (ha : A * m < Real.exp (-T)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b z, z 0 ∈ Icc 0 Y → z 1 ≤ T → ‖sp (sp z)‖ ≤ 8 →
      RefBoundsAt k (localMetric b (h m)) z C := by
  let sz (r : ℝ × V 2) : V 4 := tx r.1 (tx 0 r.2)
  let K := Icc (0 : ℝ) (Real.exp T * m) ×ˢ (sz '' (Icc 0 Y ×ˢ Metric.closedBall 0 8))
  have hc : IsCompact K := isCompact_Icc.prod
    ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
      (continuous_fst.tx (continuous_const.tx continuous_snd)))
  choose B hB using fun b =>
    hc.bddAbove_image (f := fun p => cost k (localMetric b (h p.1)) p.2) (by
      rintro ⟨m', z⟩ ⟨hm', ⟨⟨y,x⟩, ⟨hy,-⟩, rfl⟩⟩
      have hd : A * m' < rad (sp (stereo b (sz (y,x)))) := by
        rw [rad_stereo, show sz (y,x) 1 = 0 from rfl, neg_zero, Real.exp_zero]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm'.2 hf.nonneg) ?_
        rw [mul_left_comm, ← lt_inv_mul_iff₀ (Real.exp_pos T), mul_one, ← Real.exp_neg]
        exact ha
      exact ((hf.ok hm'.1 hd hy).cost_continuous k).continuousWithinAt)
  let C := max 1 (max (B false) (B true))
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C, hc, fun b z hy ht hz => ?_⟩
  have hb : B b ≤ C := by
    refine le_trans ?_ (le_max_right _ _)
    cases b
    · exact le_max_left ..
    · exact le_max_right ..
  have hd : A * m < rad (sp (stereo b z)) := by
    rw [rad_stereo]
    exact ha.trans_le (Real.exp_le_exp.mpr (neg_le_neg ht))
  have hp := hf.ok hm hd hy
  apply hp.bounds hc
  rw [hp.normalize]
  let w := z + tx 0 (tx (-z 1) 0)
  refine le_trans (hB b ⟨(Real.exp (z 1) * m, w), ?_, rfl⟩) hb
  refine ⟨⟨mul_nonneg (Real.exp_pos _).le hm,
     mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hm⟩,
    ⟨(z 0, sp (sp z)), ⟨hy, by simpa only [Metric.mem_closedBall, dist_zero_right]⟩, ?_⟩⟩
  change tx (z 0) (tx 0 (sp (sp z))) = w
  conv_rhs => rw [← tx_sp w, ← tx_sp (sp w)]
  simp only [w, sp_add, sp_tx, Pi.add_apply, tx_zero, add_zero]
  rw [show sp z 0 = z 1 from rfl, add_neg_cancel]

lemma Family.ref (hf : Family h A Y) (hm : 0 ≤ m) (ha : A * m < Real.exp (-T)) (k : ℕ) :
    Ref k (h m) Y T := by
  have good {x : V 4} (hx : sp x ≠ 0) (hy : x 0 ∈ Ico 0 Y) (ht : t x < T) : Checked h m x := by
    refine hf.ok hm ?_ (Ico_subset_Icc_self hy)
    rw [← exp_neg_t hx]
    exact ha.trans (Real.exp_lt_exp.mpr (neg_lt_neg ht))
  obtain ⟨C,hc,h⟩ := hf.bounds hm ha k
  exact ⟨fun _ hx hy ht => (good hx hy ht).smooth.cd.of_le (WithTop.coe_le_coe.mpr le_top),
    fun _ hx hy ht => (good hx hy ht).dn,
    fun _ hx hy ht => (good hx (Ioo_subset_Ico_self hy) ht).vacuum hy.1,
    C,hc,fun _ _ hy ht hz => h _ _ (Ico_subset_Icc_self hy) ht.le hz.le⟩

end Far
namespace Static
variable [API]

lemma family : Family h 20000 (53/25) where
  nonneg := by norm_num
  ok {m p} hm hd hy := by
    have hp : Zone m p := ⟨⟨hm,hd⟩, by constructor <;> rarith [hy.1,hy.2]⟩
    exact ⟨hp.h_smooth, hp.metric, ⟨_,_,hp.radial,hp.zoneFacts.L_scri⟩,
      fun e => hp.ricci_phys e.ne', hp.weyl_scri,
      fun hc => hp.eventually.mono fun _ h => h.zoneFacts.pull_dil hc⟩

public theorem makeRefAPI [CurvatureAPI] : RefAPI where
  bounds k {_ _} hm hd := family.bounds hm hd k
  ref k {_ _} hm hd := family.ref hm hd k

end Static

namespace Past.Wedge

variable {m : ℝ} {p : V 4}

lemma Zone.metric (hp : Zone m p) : Coord.IsMetricAt ∞ (h m) p :=
  ⟨hp.h_smooth.cd,hp.eventually.mono fun _ h => h.radial.symm, hp.radial.lorentz.det_ne⟩

lemma family [Static.API] [CurvatureAPI] : Family h factor (101/100) where
  nonneg := by rarith [factor_lower]
  ok {m p} hm hd hy := by
    have hp : Zone m p := ⟨⟨hm,hd⟩, by constructor <;> rarith [hy.1,hy.2]⟩
    exact ⟨hp.h_smooth, hp.metric, ⟨_,_,hp.radial,hp.L_scri⟩,
      fun e => hp.ricci e.ne', hp.weyl, fun hc => hp.eventually.mono fun _ h => h.pull_dil hc⟩

/-! ## Screen trace formula -/

lemma Zone.dL (hp : Zone m p) (hy : p 0 ≠ 0) (v : V 4)
    (hv : dy p ⬝ᵥ v = 0) (ht : Far.dt p ⬝ᵥ v = Real.exp (t p) / lap m p) :
    DA p v (L m) (-(y p) * (1 - 2*m * y p) / 2) := by
  have hb : Static.Bulk m (raw m p) := ⟨hp.raw_zone, mul_ne_zero hp.1.rate_pos.ne' hy⟩
  have ha := DA.ofCd hp.raw_smooth.cd v
  let w := fderiv ℝ (raw m) p v
  have hdy : dy (raw m p) ⬝ᵥ w = 0 :=
    (ha.chain (Static.Raw.da_y hb.zone.sp_ne w)).unique ((Static.Raw.da_y hp.sp_ne v).change hv)
      (hp.eventually.mono fun _ h => h.y_raw)
  have hdu : fderiv ℝ (Static.ret m ∘ sp) (raw m p) w = (f m p)⁻¹ := by
    have hd := hb.zone.outer.da_U w
    rw [hd.eq, (ha.chain hd).unique (hp.1.da_u v) (hp.eventually.mono fun _ h => h.ret_raw),
      ht, lap]
    rw [show Real.exp (t p) = (D p)⁻¹ by rw [D, ← exp_neg_t hp.sp_ne, Real.exp_neg, inv_inv]]
    have := hp.D_pos
    have := hp.1.H_pos
    have := hp.f_pos
    field_simp
  have hdr : DA (raw m p) w (Static.r m) (-(1 - 2*m * y p) / 2) := by
    refine (DA.ofCd hb.r_smooth.cd w).change ?_
    rw [hb.d_r w, hdy, hdu, mul_zero, sub_zero, hp.f_flux, Static.flux_eq, inv_div,
      neg_mul, mul_div_cancel₀ _ hb.r_good.pos.ne', Static.H_y, hp.y_raw]
  apply ha.chain
  have he : (fun p => y p * Static.r m p) =ᶠ[𝓝 (raw m p)] Static.L m :=
    hb.eventually.mono fun _ h => mul_div_cancel₀ _ h.y_ne
  refine ((((Static.Raw.da_y hb.zone.sp_ne w).change hdy).mul hdr).congr he).change ?_
  rw [hp.y_raw]
  rarith

namespace Trace

variable {b : Bool} {z : V 4}

def Y (z : V 4) := Real.exp (z 1) * z 0

abbrev K (b : Bool) (m : ℝ) := localMetric b (h m)

abbrev e (i : Fin 2) : V 4 := Pi.single i.succ.succ 1

/-- Screen orthogonal (in Y,t plane). -/
abbrev Orth (v : V 4) := sp (sp v) = 0

abbrev ds (b : Bool) (z v : V 4) := jacmat (stereo b) z *ᵥ v

lemma ds_da (b : Bool) (z v : V 4) : DA z v (stereo b) (ds b z v) :=
  (DA.ofDiff (differentiableAt_stereo b z) v).change (jacmat_mulVec ..).symm

lemma Y_cd : ContDiffAt ℝ ∞ Y z :=
  ((contDiff_apply ..).exp.mul (contDiff_apply ..)).contDiffAt

lemma Y_d (b : Bool) (z v : V 4) :
    fderiv ℝ Y z v = dy (stereo b z) ⬝ᵥ ds b z v :=
  ((ds_da b z v).chain (Static.Raw.da_y (sp_stereo_ne_zero b z) _)).unique
    (DA.ofCd Y_cd v) (.of_forall (y_stereo b)) |>.symm

lemma Y_d' (z v : V 4) :
    fderiv ℝ Y z v = Real.exp (z 1) * (v 0 + z 0 * v 1) := by
  rw [Y_d true, Far.dy_dot (sp_stereo_ne_zero true z)]
  simp only [ds, t_stereo, stereo_zero, zero_jac_stereo, dt_jac_stereo]

lemma e_zero (i : Fin 2) : e i 0 = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm _
lemma e_one (i : Fin 2) : e i 1 = 0 :=
  Pi.single_eq_of_ne (show (0 : Fin 3).succ ≠ i.succ.succ from
    fun he => Fin.succ_ne_zero _ (Fin.succ_inj.mp he.symm)) _

lemma Y_pd (i : Fin 2) : pd i.succ.succ Y = fun _ => 0 := by
  funext z
  change fderiv ℝ Y z (e i) = _
  rw [Y_d', e_zero, e_one]; rarith

lemma Y_dot (z v : V 4) :
    (fun i => pd i Y z) ⬝ᵥ v = fderiv ℝ Y z v := by
  rw [dotProduct_comm]; exact (fderiv_apply_eq_sum_pd ..).symm

abbrev n (b : Bool) (m : ℝ) (z : V 4) := Coord.gradUp (K b m) Y z

variable (hz : Zone m (stereo b z))
include hz

lemma evt : ∀ᶠ w in 𝓝 z, Zone m (stereo b w) :=
  (differentiableAt_stereo b z).continuousAt.eventually hz.eventually

lemma mk : Coord.IsMetricAt ∞ (K b m) z :=
  hz.metric.pullback (contDiff_stereo b).contDiffAt (det_stereo_ne b z)

lemma shape : Shape (K b m z) (z 0) := hz.radial.stereo.1
lemma fs : Far.f (K b m z) = lap m (stereo b z) := hz.radial.stereo.2.1
lemma zero : bsh (K b m z) = 0 := hz.radial.stereo.2.2.2

lemma bil_n (v : V 4) : bil (K b m z) (n b m z) v = (fun i => pd i Y z) ⬝ᵥ v :=
  (shape hz).lorentz.bil_raise_left ..

lemma n_eq :
    n b m z = (Real.exp (z 1) / lap m (stereo b z)) • nvec (z 0) 0 := by
  refine ext_bil_left (mk hz).det_ne fun v => ?_
  calc
    _ = Real.exp (z 1) * (v 0 + z 0 * v 1) := by rw [bil_n hz, Y_dot, Y_d']
    _ = _ := by
      have he := (shape hz).bil_nvec v
      rw [zero hz, fs hz] at he
      rw [bil_smul_left, he, ← mul_assoc, div_mul_cancel₀ _ hz.lap_pos.ne']

lemma orth_n : Orth (n b m z) := by
  rw [n_eq hz, Orth, sp_smul, sp_smul, nvec, sp_tx, sp_tx, smul_zero]

lemma Y_n : fderiv ℝ Y z (n b m z) = 0 := by
  rw [Y_d', n_eq hz, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, nvec_zero, nvec_one]
  rarith

lemma l_d (hy : z 0 ≠ 0) : DA z (n b m z) (L m ∘ stereo b)
    (-(Y z) * (1 - 2*m * Y z) / 2) := by
  have h : y (stereo b z) = Y z := y_stereo ..
  rw [← h]
  refine (ds_da ..).chain (hz.dL hy _ ((Y_d ..).symm.trans (Y_n hz)) ?_)
  rw [ds, dt_jac_stereo, t_stereo, n_eq hz, Pi.smul_apply, nvec_one, smul_eq_mul, mul_one]

lemma dk (v v₁ v₂ : V 4) :
    DA z v (fun w => bil (K b m w) v₁ v₂) (bil (fderiv ℝ (K b m) z v) v₁ v₂) := by
  let B : Mat 4 4 →ₗ[ℝ] ℝ :=
    { toFun := fun g => bil g v₁ v₂
      map_add' := fun a b => by simp [bil, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c a => by simp [bil, Matrix.smul_mulVec, dotProduct_smul] }
  exact (DA.ofCd (mk hz).contDiffAt v).chain
    ⟨_, B.toContinuousLinearMap.hasFDerivAt, rfl⟩

lemma perp {v : V 4} (hv : Orth v) (i : Fin 2) : bil (K b m z) v (e i) = 0 := by
  rw [(shape hz).bil_eq, zero hz, form, e_one, e_zero, hv]
  simp [bil]

lemma mixed (v : V 4) (i : Fin 2) :
    bil (fderiv ℝ (K b m) z v) (n b m z) (e i) = 0 :=
  (dk hz ..).unique (DA.const 0)
    ((evt hz).mono fun _ h => perp h (orth_n hz) i)

lemma σ_eq :
    σ (K b m z) =
      (L m (stereo b z)^2 * sph.factor (sp (sp z))^2) • (1 : Mat 2 2) :=
  hz.radial.stereo.2.2.1

lemma ee (i j : Fin 2) :
    bil (K b m z) (e i) (e j) =
      (L m (stereo b z)^2 * sph.factor (sp (sp z))^2) * (1 : Mat 2 2) i j := by
  rw [e, e, bil_single]; exact congrArg (fun g => g i j) (σ_eq hz)

lemma sph_d : DA z (n b m z) (fun w => sph.factor (sp (sp w))^2) 0 := by
  have hd : DA z (n b m z) (fun w => sp (sp w)) 0 :=
    ⟨_, ((spCLM 2).comp (spCLM 3)).hasFDerivAt, orth_n hz⟩
  exact hd.chain ((DA.ofCd ((sph.contDiff_factor _).contDiffAt.pow 2) 0).change
    (map_zero _))

def rate (b : Bool) (m : ℝ) (z : V 4) : ℝ :=
  (1 - 2*m * Y z) / L m (stereo b z)

lemma ee_d (hy : z 0 ≠ 0) (i j : Fin 2) :
    bil (fderiv ℝ (K b m) z (n b m z)) (e i) (e j) =
      -(Y z) * rate b m z * bil (K b m z) (e i) (e j) := by
  have hd : DA z (n b m z) (fun w => L m (stereo b w)^2)
      (-(Y z) * rate b m z * L m (stereo b z)^2) := by
    simp only [rate, pow_two]
    rw [mul_assoc (-(Y z)), ← mul_assoc ((1 - 2*m * Y z) / _),
      div_mul_cancel₀ _ hz.L_pos.ne']
    exact ((l_d hz hy).mul (l_d hz hy)).change (by rw [Function.comp_apply]; rarith)
  rw [(dk hz ..).unique ((hd.mul (sph_d hz)).mul (DA.const _))
      ((evt hz).mono fun _ h => ee h i j), ee hz]
  rarith

variable [CurvatureAPI]

lemma hessian (hy : z 0 ≠ 0) (i j : Fin 2) :
    Coord.hessian (K b m) Y z i.succ.succ j.succ.succ =
      -(Y z) * (rate b m z / 2) * σ (K b m z) i j := by
  rw [Coord.hessian, Matrix.of_apply, Y_pd, pd_const]
  have he := ((mk hz).of_le (by decide)).bil_christApply (n b m z) (e i) (e j)
  rw [mixed hz, mixed hz, ee_d hz hy, bil_n hz, dotProduct_comm] at he
  simp only [dotProduct, e, bil_single, Coord.christApply_single] at he
  rw [he, σ, Matrix.submatrix_apply]
  rarith

variable [ConformalAPI] [Static.API]

lemma Saa_eq (hy : z 0 ≠ 0) :
    Saa (K b m) z = (rate b m z / 2) • σ (K b m z) := by
  let g := phys (h m)
  have hg : Coord.IsMetricAt 2 g (stereo b z) :=
    (((hz.raw_zone.metric_phys (mul_ne_zero hz.1.rate_pos.ne' hy)).of_le (by decide)).pullback
      (hz.raw_smooth.cd.of_le (by decide)) hz.det_raw).congr
        (hz.eventually.mono fun _ h => h.raw_phys.symm)
  have hh := hg.pullback (contDiff_stereo b).contDiffAt (det_stereo_ne b z)
  have hvac : Coord.ricci (Coord.pullback (stereo b) g) z = 0 := by
    rw [hg.ricci_pullback (contDiff_stereo b).contDiffAt (det_stereo_ne b z),
      Coord.pullback, show Coord.ricci g _ = _ from hz.ricci hy]
    simp [pull]
  have hs : Coord.schouten (Coord.pullback (stereo b) g) z = 0 := by
    simpa [hvac] using hh.schouten_eq_iff 0
  have hn : Y z ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hy
  have hc := ((mk hz).of_le (by decide)).conformal_schouten hh
    (Y_cd.of_le (by decide)) hn (by
      filter_upwards [Y_cd.continuousAt.eventually_ne hn] with w hw
      rw [Coord.pullback, show g = phys (h m) from rfl, phys, ← smul_pull,
        show y (stereo b w) = Y w from y_stereo ..,
        inv_pow, smul_inv_smul₀ (pow_ne_zero _ hw)]
      rfl)
  rw [hs, show (∑ i, pd i Y z * Coord.gradUp (K b m) Y z i) = 0 from
    (Y_dot ..).trans (Y_n hz), zero_smul, sub_zero, zero_sub] at hc
  ext i j
  have he := congrArg (fun g => g i.succ.succ j.succ.succ) hc
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, hessian hz hy i j] at he
  rw [Saa, σ, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  refine mul_left_cancel₀ (pow_ne_zero 2 hn) ?_
  rarith [he]

lemma tr_eq : trS (K b m) z = rate b m z := by
  have he : Saa (K b m) z = (rate b m z / 2) • σ (K b m z) := by
    by_cases hy : z 0 = 0
    · let p (t : ℝ) := z + t • Pi.single 0 (1 : ℝ)
      have ht : Tendsto p (𝓝[>] 0) (𝓝 z) := by
        have : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
        simpa [p] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hr : ContinuousAt (rate b m) z :=
        (continuousAt_const.sub (continuousAt_const.mul Y_cd.continuousAt)).div
          (hz.L_smooth.cd.continuousAt.comp (differentiableAt_stereo b z).continuousAt)
          hz.L_pos.ne'
      have hs : ContinuousAt (Saa (K b m)) z :=
        ((mk hz).schouten_contDiffAt (s := 0) (by decide)).continuousAt.matrix_submatrix ..
      have hc : ContinuousAt (fun w => (rate b m w / 2) • σ (K b m w)) z :=
        (hr.div_const 2).smul ((mk hz).contDiffAt.continuousAt.matrix_submatrix ..)
      refine tendsto_nhds_unique ((hs.tendsto.comp ht).congr' ?_) (hc.tendsto.comp ht)
      filter_upwards [ht.eventually (evt hz), self_mem_nhdsWithin] with t hz' (ht : 0 < t)
      exact Saa_eq hz' (by simp [p, hy, ht.ne'])
    · exact Saa_eq hz hy
  rw [trS, he, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (shape hz).posDef.det_ne), Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  norm_num

lemma tr_scri (hy : z 0 = 0) : trS (K b m) z = 1 := by
  rw [tr_eq hz, rate, hz.L_scri hy, Y, hy]; simp

lemma tr_pd (i : Fin 2) : pd i.succ.succ (trS (K b m)) z = 0 := by
  let p (t : ℝ) := z + t • e i
  have hd : HasDerivAt p (e i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add z
  have he : p 0 = z := by simp [p]
  by_cases hc : DifferentiableAt ℝ (trS (K b m)) z
  · have h : HasDerivAt (trS (K b m) ∘ p)
        (pd i.succ.succ (trS (K b m)) z) 0 :=
      (show HasFDerivAt (trS (K b m)) (fderiv ℝ (trS (K b m)) z) (p 0) by
        rw [he]; exact hc.hasFDerivAt).comp_hasDerivAt _ hd
    refine h.unique ((hasDerivAt_const _ (rate b m z)).congr_of_eventuallyEq ?_)
    have ht : Tendsto p (𝓝 0) (𝓝 z) := (by rw [he] : 𝓝 (p 0) = 𝓝 z) ▸ hd.continuousAt.tendsto
    filter_upwards [ht.eventually (evt hz)] with t ht
    have h₀ : p t 0 = z 0 := by simp [p]
    have h₁ : p t 1 = z 1 := by simp [p, e_one]
    rw [Function.comp_apply, tr_eq ht, rate, rate, Y, Y, h₀, h₁,
      L_equal (by simp [D, h₁]) (show stereo b (p t) 0 = stereo b z 0 from h₀)]
  · rw [pd, fderiv_zero_of_not_differentiableAt hc]; rfl

end Trace

public theorem makeRefAPI [CurvatureAPI] [ConformalAPI] [Static.API] : RefAPI where
  ref k {_ _} hm hd := family.ref hm hd k
  tr_scri hz hy := Trace.tr_scri hz hy
  radial {m T} b hm hd z hy ht _ i := by
    have hz : Zone m (stereo b z) := by
      refine ⟨⟨hm,?_⟩, ?_⟩
      · rw [rad_stereo]
        exact hd.trans (Real.exp_lt_exp.mpr (neg_lt_neg ht))
      · rw [stereo_zero]
        constructor <;> rarith [hy.1,hy.2]
    exact Trace.tr_pd hz i

end Past.Wedge
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Static.makeRefAPI SmoothBranching.Past.Wedge.makeRefAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
