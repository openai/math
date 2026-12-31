module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Steps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Canvas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Wall column profiles

ADS launch theorem; SB ADg2.
To span the ten charges, rather than moving mass columns around by
boosts, we write down boundary TT data constructed linearly from
Killing fields Y. Schematically,

  dT⊗Y + Y⊗dT + dT(Y) (g + 5 dT² − dz²).

The flux of this tensor against Y is positive wherever Y is nonzero;
this includes some point at time 0 already. To see that this flux does
compute the linear constraint obstruction when the data are multiplied
by a time cutoff (here we prove the wall-local part in `ColumnLaw`),
we use `Face.flux` — the same formula that resolves the resonance when
adding a column with no cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped TensorLinear

open _root_.Filter Canvas Ext
open scoped _root_.ContDiff Real Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ### The profile -/

/-- Vector or covector fields. -/
abbrev Vec := V 4 → V 4

/-- Lower the index. -/
def lower (g : Tensor) (Y : Vec) : Vec := fun p => g p *ᵥ Y p

def dyad (u v : Vec) : Tensor := fun p => Matrix.vecMulVec (u p) (v p)

/-- The time vector (or covector). -/
def unitTime : V 4 := tx 1 0

/-- Constant time covector. -/
def pulse : Vec := fun _ => unitTime

/-- Time component of a field. -/
def lapse (Y : Vec) (p : V 4) : ℝ := unitTime ⬝ᵥ Y p

/-- The auxiliary background in the profile. -/
def body : Tensor :=
  emptyMetric + (5 : ℝ) • dyad pulse pulse + (-1 : ℝ) • dyad dz dz

/-- The profile. It will be transverse-traceless (as boundary stress)
if Y is Killing. -/
def stress (Y : Vec) : Tensor :=
  let w := lower emptyMetric Y
  dyad pulse w + dyad w pulse + lapse Y • body

lemma stress_apply (Y : Vec) (p : V 4) :
    stress Y p =
      Matrix.vecMulVec unitTime (emptyMetric p *ᵥ Y p) +
      Matrix.vecMulVec (emptyMetric p *ᵥ Y p) unitTime +
      (unitTime ⬝ᵥ Y p) • body p := rfl

lemma body_apply (p : V 4) :
    body p =
      emptyMetric p + (5 : ℝ) • Matrix.vecMulVec unitTime unitTime +
        (-1 : ℝ) • Matrix.vecMulVec (dz p) (dz p) := rfl

lemma unit_dot (v : V 4) : unitTime ⬝ᵥ v = v 0 := by
  simp [unitTime, tx_dot]

lemma unit_unit : unitTime ⬝ᵥ unitTime = 1 :=
  (unit_dot _).trans (tx_zero ..)

def stressLinear : Vec →ₗ[ℝ] Tensor where
  toFun := stress
  map_add' Y Z := by
    funext p
    rw [Pi.add_apply, stress_apply, stress_apply, stress_apply, Pi.add_apply, Matrix.mulVec_add,
      Matrix.vecMulVec_add, Matrix.add_vecMulVec, dotProduct_add, add_smul]
    abel
  map_smul' c Y := by
    funext p
    rw [RingHom.id_apply, stress_apply, Pi.smul_apply, Matrix.mulVec_smul,
      Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, dotProduct_smul, smul_assoc,
      Pi.smul_apply, stress_apply, smul_add, smul_add]

variable {p : V 4} {g : Tensor} {u v Y : Vec}

section Regularity

lemma smooth_dyad (hu : Smooth u p) (hv : Smooth v p) : Smooth (dyad u v) p := by
  have h : ContDiff ℝ ∞ (fun t : V 4 × V 4 => Matrix.vecMulVec t.1 t.2) := by
    unfold Matrix.vecMulVec
    refine contDiff_matrix.mpr fun i j => ?_
    simp only [Matrix.of_apply]
    fun_prop
  exact (smooth_of h).comp (hu.prodMk hv)

lemma tensor_dyad (hu : Smooth u p) : IsTensor (dyad u u) p :=
  ⟨smooth_dyad hu hu, Eventually.of_forall fun _ => Matrix.transpose_vecMulVec ..⟩

lemma smooth_lower (hg : Smooth g p) (hy : Smooth Y p) : Smooth (lower g Y) p :=
  (hg.and hy).mono fun _ h => h.1.matrix_mulVec h.2

lemma smooth_lapse (hy : Smooth Y p) : Smooth (lapse Y) p :=
  hy.mono fun _ h => contDiffAt_const.dotProduct h

lemma around (hp : rad (sp p) < π) : ∀ᶠ q in 𝓝 p, rad (sp q) < π :=
  continuous_radius.continuousAt.eventually (gt_mem_nhds hp)

variable [Canvas.EmptyAPI]

lemma empty_tensor (hp : rad (sp p) < π) : IsTensor emptyMetric p :=
  ⟨smooth_of EmptyAPI.smooth, (around hp).mono fun _ h => (EmptyAPI.sliced h).isSymm⟩

variable [Canvas.API]

lemma tensor_body (hp : rad (sp p) < π) : IsTensor body p :=
  ((empty_tensor hp).add ((tensor_dyad smooth_const).const_smul 5)).add
    ((tensor_dyad dz_smooth).const_smul (-1))

lemma tensor_stress (hp : rad (sp p) < π) (hy : Smooth Y p) : IsTensor (stress Y) p := by
  refine IsTensor.add ?_ ((tensor_body hp).smul (smooth_lapse hy))
  have hw := smooth_lower (empty_tensor hp).smooth hy
  refine ⟨(smooth_dyad smooth_const hw).add (smooth_dyad hw smooth_const),
    Eventually.of_forall fun q => ?_⟩
  unfold Matrix.IsSymm
  rw [Pi.add_apply, dyad, dyad, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec, add_comm]

end Regularity

lemma past_wall (hp : rad (sp p) ≤ π / 2) : rad (sp p) < π :=
  hp.trans_lt (half_lt_self Real.pi_pos)

lemma sp_wall (hp : rad (sp p) = π / 2) : sp p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ Real.pi_div_two_pos)

lemma around_sp (hp : sp p ≠ 0) : ∀ᶠ q in 𝓝 p, sp q ≠ 0 :=
  continuous_sp.continuousAt.eventually_ne hp

lemma swap {g : Mat 4 4} (hs : g.IsSymm) (u v : V 4) :
    u ⬝ᵥ g *ᵥ v = (g *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs.eq]

lemma swap' {g : Mat 4 4} (hs : g.IsSymm) (u v : V 4) :
    u ⬝ᵥ g *ᵥ v = v ⬝ᵥ g *ᵥ u := by
  rw [swap hs, dotProduct_comm]

lemma raise_lower (hg : MetricHere g p) (u : V 4) : (g p)⁻¹ *ᵥ g p *ᵥ u = u := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det),
    Matrix.one_mulVec]

lemma lower_raise (hg : MetricHere g p) (u : V 4) : g p *ᵥ (g p)⁻¹ *ᵥ u = u := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det),
    Matrix.one_mulVec]

lemma unit_normal (hp : sp p ≠ 0) : unitTime ⬝ᵥ dz p = 0 := by
  simp [dz_eq hp, dotProduct_smul, unit_dot]

/-! ### Profile at the wall and in a collar -/

section Algebra

variable [Canvas.EmptyAPI]

lemma time_vec : emptyMetric p *ᵥ unitTime = -unitTime := EmptyAPI.time _

lemma time_inv (hg : MetricHere emptyMetric p) :
    (emptyMetric p)⁻¹ *ᵥ unitTime = -unitTime := by
  have := raise_lower hg unitTime
  rwa [time_vec, Matrix.mulVec_neg, neg_eq_iff_eq_neg] at this

lemma normal_inv (hg : MetricHere emptyMetric p) (hp : sp p ≠ 0) :
    (emptyMetric p)⁻¹ *ᵥ dz p = dz p := by
  simpa only [empty_dz hp] using raise_lower hg (dz p)

lemma stress_normal (hg : MetricHere emptyMetric p) (hp : sp p ≠ 0) (Y : Vec) :
    stress Y p *ᵥ dz p = (dz p ⬝ᵥ Y p) • unitTime +
      (lapse Y p * (1 - dz p ⬝ᵥ dz p)) • dz p := by
  simp only [stress_apply, body_apply, Matrix.add_mulVec, dyad_mulVec, unit_normal hp,
    Matrix.smul_mulVec, empty_dz hp]
  rw [← swap hg.isSymm, empty_dz hp, dotProduct_comm (Y p)]
  unfold lapse
  module

variable [CoreAPI]

lemma trace_body (hp : rad (sp p) = π / 2) :
    EE.pair (emptyMetric p)⁻¹ (body p) = -2 := by
  rw [body_apply, EE.pair_add, EE.pair_add, (wallPair hp).trace_metric, EE.pair_smul,
    EE.pair_smul, (wallPair hp).trace_normal, pair_dyad, time_inv (empty_metric hp.le),
    dotProduct_neg, unit_unit]
  norm_num

lemma trace_stress (hp : rad (sp p) = π / 2) (Y : Vec) :
    EE.pair (emptyMetric p)⁻¹ (stress Y p) = 0 := by
  have hg := empty_metric hp.le
  rw [stress_apply, EE.pair_add, EE.pair_add, pair_dyad, pair_dyad, raise_lower hg,
    swap' hg.isSymm.inv (emptyMetric p *ᵥ Y p), raise_lower hg,
    EE.pair_smul, trace_body hp]
  ring

lemma stress_read (hp : rad (sp p) = π / 2) (Y : Vec) :
    (stress Y p *ᵥ Y p) 0 =
      let v := Y p - lapse Y p • unitTime
      bil (emptyMetric p) v v + 2 * lapse Y p ^ 2 := by
  simp only [← unit_dot, stress_apply, body_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    dyad_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, unit_unit,
    unit_normal (sp_wall hp)]
  simp only [bil, lapse, Matrix.mulVec_sub, Matrix.mulVec_smul, time_vec, sub_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul, unit_unit]
  rw [swap (empty_metric hp.le).isSymm unitTime, time_vec, neg_dotProduct,
    dotProduct_comm (Y p) unitTime, dotProduct_comm (emptyMetric p *ᵥ Y p)]
  ring

lemma stress_pos (hp : rad (sp p) = π / 2) (hy : Y p ≠ 0) :
    0 < (stress Y p *ᵥ Y p) 0 := by
  rw [stress_read hp]
  let v := Y p - lapse Y p • unitTime
  change 0 < bil _ v v + _
  by_cases hv : v = 0
  · have ha : lapse Y p ≠ 0 := by
      intro h
      exact hy (by simpa [v, h] using hv)
    rw [hv, bil, zero_dotProduct, zero_add]
    positivity
  refine add_pos_of_pos_of_nonneg ?_ (by positivity)
  have hs := EmptyAPI.sliced (past_wall hp.le)
  refine hs.perp_pos (v := unitTime) ?_ ?_ hv
  · rw [bil, time_vec, dotProduct_neg, unit_unit]
    norm_num
  · rw [bil, swap hs.isSymm, time_vec, neg_dotProduct]
    simp [v, lapse, dotProduct_sub, dotProduct_smul, unit_unit]

lemma stress_nonneg (hp : rad (sp p) = π / 2) (Y : Vec) :
    0 ≤ (stress Y p *ᵥ Y p) 0 := by
  by_cases hy : Y p = 0
  · simp [hy]
  · exact (stress_pos hp hy).le

end Algebra

/-! ### Covariant differentiation -/

/-- Covariant derivative of a 1-form; first index differentiating. -/
def cov (g : Tensor) (u : Vec) : Tensor := fun p =>
  Matrix.of fun i j => pd i u p j - ∑ a, Coord.christ g p a i j * u p a

section Cov

lemma cov_congr (e : u =ᶠ[𝓝 p] v) : cov g u p = cov g v p := by
  ext i j
  simp only [cov, Matrix.of_apply]
  erw [(e.pd i).self_of_nhds, e.self_of_nhds]

lemma pd_dyad (hu : Smooth u p) (hv : Smooth v p) (i j k : Fin 4) :
    pd i (dyad u v) p j k =
      pd i u p j * v p k + u p j * pd i v p k := by
  erw [← pd_matrix_elem (smooth_dyad hu hv).diff]
  have du := differentiableAt_pi.mp hu.diff
  have dv := differentiableAt_pi.mp hv.diff
  change pd i (fun q => u q j * v q k) p = _
  erw [pd_fun_mul (du j) (dv k), pd_apply hu.diff, pd_apply hv.diff]

lemma div_dyad (hu : Smooth u p) (hv : Smooth v p) :
    Coord.div g (dyad u v) p =
      EE.pair (g p)⁻¹ (cov g u p) • v p + (cov g v p)ᵀ *ᵥ (g p)⁻¹ *ᵥ u p := by
  have e (i j k) : Coord.nabla g (dyad u v) p i j k =
      cov g u p i j * v p k + u p j * cov g v p i k := by
    erw [Coord.nabla, pd_dyad hu hv]
    tensor_linear unfolding [dyad, cov]
  unfold Coord.div
  simp_rw [e]
  tensor_linear unfolding [EE.pair]

lemma metric_one (hg : MetricHere g p) : Coord.IsMetricAt 1 g p :=
  hg.metric.of_le (by simp)

variable [CurvatureAPI]

lemma div_metric (hg : MetricHere g p) : Coord.div g g p = 0 := by
  ext i
  simp [Coord.div, CurvatureAPI.nabla_metric (metric_one hg)]

lemma metric_pd (hg : MetricHere g p) (i j k : Fin 4) :
    pd i g p j k =
      ∑ a, (Coord.christ g p a i j * g p a k + Coord.christ g p a i k * g p j a) := by
  apply sub_eq_zero.mp
  change Coord.nabla g g p i j k = 0
  rw [CurvatureAPI.nabla_metric (metric_one hg)]
  rfl

lemma cov_symm (hg : MetricHere g p) (h : ∀ i j, pd i u p j = pd j u p i) :
    (cov g u p).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp only [cov, Matrix.transpose_apply, Matrix.of_apply]
  rw [h]
  simp_rw [CurvatureAPI.christ_symm (metric_one hg) _ j i]

lemma cov_lower (hg : MetricHere g p) (hy : Smooth Y p) (i j : Fin 4) :
    cov g (lower g Y) p i j =
      ∑ a, g p j a * (pd i Y p a + ∑ b, Coord.christ g p a i b * Y p b) := by
  simp only [cov, Matrix.of_apply, lower]
  erw [pd_matrix_mulVec hg.smooth.diff hy.diff]
  tensor_linear [metric_pd hg]

lemma cov_pair (hg : MetricHere g p) (hu : Smooth u p) (hy : Smooth Y p) :
    (fun i => pd i (fun q => u q ⬝ᵥ Y q) p) =
      cov g u p *ᵥ Y p + cov g (lower g Y) p *ᵥ (g p)⁻¹ *ᵥ u p := by
  have e : ((g p)⁻¹ *ᵥ u p) ᵥ* g p = u p := by
    rw [← Matrix.mulVec_transpose, hg.isSymm.eq, lower_raise hg]
  ext i
  erw [pd_dotProduct hu.diff hy.diff]
  rw [Pi.add_apply]
  change _ = _ + ∑ j, cov g (lower g Y) p i j * _
  simp_rw [cov_lower hg hy]
  tensor_linear unfolding [cov] [e]

lemma cov_lie (hg : MetricHere g p) (hy : Smooth Y p) :
    cov g (lower g Y) p + (cov g (lower g Y) p)ᵀ = KV.lie g Y p := by
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, cov_lower hg hy, cov_lower hg hy, KV.lie]
  have e : fderiv ℝ g p (Y p) i j =
      ∑ b, Y p b * ∑ a, (Coord.christ g p a b i * g p a j +
        Coord.christ g p a b j * g p i a) := by
    erw [fderiv_apply_eq_sum_pd g, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    erw [Matrix.smul_apply, smul_eq_mul, metric_pd hg]
  erw [Matrix.add_apply, Matrix.add_apply, e]
  tensor_linear [hg.isSymm.eq, CurvatureAPI.christ_symm (metric_one hg),
    jacmat_apply Y p]

end Cov

lemma half_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (h : x + x = 0) : x = 0 :=
  (smul_eq_zero.mp ((two_smul ℝ x).trans h)).resolve_left (by norm_num)

lemma pulse_smooth : Smooth pulse p := smooth_const

lemma time_derivative (hg : MetricHere emptyMetric p) :
    fderiv ℝ emptyMetric p unitTime = 0 := by
  let f (t : ℝ) := p + t • unitTime
  have hf : HasDerivAt f unitTime 0 := by
    simpa [f] using ((hasDerivAt_id' (0 : ℝ)).smul_const unitTime).const_add p
  have hd : HasDerivAt (emptyMetric ∘ f) (fderiv ℝ emptyMetric p unitTime) 0 :=
    HasFDerivAt.comp_hasDerivAt _ (by simpa [f] using! hg.smooth.diff.hasFDerivAt) hf
  refine hd.unique ((hasDerivAt_const _ (emptyMetric p)).congr_of_eventuallyEq ?_)
  refine Eventually.of_forall fun t => emptyMetric_eq_of_sp ?_
  simp [f, unitTime, sp_add, sp_smul]

lemma time_parallel [CurvatureAPI] [Canvas.EmptyAPI] (hg : MetricHere emptyMetric p) :
    cov emptyMetric pulse p = 0 := by
  have he : lower emptyMetric (fun _ => -unitTime) = pulse := by
    funext q
    simp [lower, pulse, Matrix.mulVec_neg, time_vec]
  have hs : (cov emptyMetric pulse p).IsSymm :=
    cov_symm (u := pulse) hg (by intro i j; unfold pulse; erw [pd_const, pd_const]; rfl)
  have hj : jacmat (fun _ => -unitTime) p = 0 := by ext; simp [jacmat_apply, pd_const]
  have e := cov_lie hg (Y := fun _ => -unitTime) smooth_const
  erw [he, hs.eq, KV.lie, hj, map_neg, time_derivative hg] at e
  exact half_zero (by simpa using e)

lemma dz_dot (hp : sp p ≠ 0) : dz p ⬝ᵥ dz p = 1 - z p ^ 2 := by
  rw [dz_eq hp, smul_dotProduct, dotProduct_smul, tx_dot, sp_tx,
    rad_eq_one.mp (rad_dir hp), zero_mul, zero_add, smul_eq_mul, smul_eq_mul, z_eq]
  linear_combination Real.sin_sq_add_cos_sq (rad (sp p))

lemma dz_dot_derivative [Canvas.API] (hp : rad (sp p) = π / 2) (i : Fin 4) :
    pd i (fun q => dz q ⬝ᵥ dz q) p = 0 := by
  have e : (fun q => dz q ⬝ᵥ dz q) =ᶠ[𝓝 p] (fun _ => 1) - z ^ (2 : ℕ) :=
    (around_sp (sp_wall hp)).mono fun _ h => dz_dot h
  have hd : DifferentiableAt ℝ (z ^ (2 : ℕ)) p := (smooth_z.pow 2).diff
  erw [(e.pd i).self_of_nhds, pd_sub (differentiableAt_const _) hd, pd_z_pow, pd_const,
    z_wall hp]
  norm_num

lemma normal_geodesic [CurvatureAPI] [Canvas.API] [Canvas.EmptyAPI] [CoreAPI]
    (hp : rad (sp p) = π / 2) :
    (cov emptyMetric dz p)ᵀ *ᵥ dz p = 0 := by
  have hg := empty_metric hp.le
  have hs : (cov emptyMetric dz p).IsSymm := by
    refine cov_symm hg fun i j => ?_
    erw [← pd_apply dz_smooth.diff, ← pd_apply dz_smooth.diff]
    exact pd_comm (by simpa using! (smooth_z (p := p)).cd_nat 2) i j
  have he : lower emptyMetric dz =ᶠ[𝓝 p] dz :=
    (around_sp (sp_wall hp)).mono fun _ h => empty_dz h
  have e := cov_pair hg dz_smooth dz_smooth
  rw [cov_congr he, (wallPair hp).normal_inv] at e
  rw [hs.eq]
  refine half_zero (e.symm.trans ?_)
  exact funext (dz_dot_derivative hp)

lemma div_const_smul {h : Tensor} (hg : MetricHere g p) (hh : IsTensor h p) (c : ℝ) :
    Coord.div g (c • h) p = c • Coord.div g h p := by
  have e := div_smul hg hh (f := fun _ => c) smooth_const
  have ed : (fun i => pd i (fun _ => c) p) = 0 := funext fun _ => pd_const c
  erw [ed, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at e
  exact e

/-! ### The boundary divergence calculation

Write e for the time covector, also denoting the time vector with
the same entries (so a sign when raising or lowering).
Suppose Y is Killing, with compact scale factor F. Write w for Y
lowered and a for e·Y.

* Thus div Y = 4 F, ∇_{−e} w = 2 F e − da, and da·e = F.
* Hence div(e⊗w + w⊗e) = 6 F e − da.
* The body g + 5 e² − dz² has divergence multiple of dz.
  After multiplying it by a we get da − 5 F e (modulo dz).
* Hence div(stress) = F e (modulo dz). This is also (stress · ∇z)/z;
  thus as boundary stress, divergence-free.
-/

section Divergence

/-- The time component's differential. -/
def dLapse (Y : Vec) (p : V 4) : V 4 := fun i => pd i (lapse Y) p

/-- The part linear in w, the lowered field. -/
def cross (w : Vec) : Tensor := dyad pulse w + dyad w pulse

lemma smooth_cross {w : Vec} (hw : Smooth w p) : Smooth (cross w) p :=
  (smooth_dyad pulse_smooth hw).add (smooth_dyad hw pulse_smooth)

variable [Canvas.EmptyAPI] [CurvatureAPI]

variable [CoreAPI]

lemma cross_div (hp : rad (sp p) = π / 2) (hy : Smooth Y p) (F : ℝ)
    (hf : KV.lie emptyMetric Y p = (2 * F) • emptyMetric p) :
    unitTime ⬝ᵥ dLapse Y p = F ∧
    Coord.div emptyMetric (cross (lower emptyMetric Y)) p =
      (6 * F) • unitTime - dLapse Y p := by
  have hg := empty_metric hp.le
  let w := lower emptyMetric Y
  have hw : Smooth w p := smooth_lower hg.smooth hy
  let C := cov emptyMetric w p
  have ec : C + Cᵀ = (2 * F) • emptyMetric p := (cov_lie hg hy).trans hf
  have ea : dLapse Y p = C *ᵥ -unitTime := by
    have e := cov_pair hg pulse_smooth hy
    rw [time_parallel hg, Matrix.zero_mulVec, zero_add] at e
    rw [← time_inv hg]
    exact e
  have et : Cᵀ *ᵥ -unitTime = (2 * F) • unitTime - dLapse Y p := by
    rw [eq_sub_iff_add_eq', ea, ← Matrix.add_mulVec, ec, Matrix.smul_mulVec,
      Matrix.mulVec_neg, time_vec, neg_neg]
  constructor
  · have e : unitTime ⬝ᵥ Cᵀ *ᵥ -unitTime = unitTime ⬝ᵥ dLapse Y p := by
      rw [ea]
      tensor_linear
    rw [et, dotProduct_sub, dotProduct_smul, unit_unit, smul_eq_mul] at e
    linear_combination -e/2
  · have htrace : EE.pair (emptyMetric p)⁻¹ C = 4 * F := by
      have e : EE.pair (emptyMetric p)⁻¹ Cᵀ = EE.pair (emptyMetric p)⁻¹ C := by
        tensor_linear unfolding [EE.pair] [hg.isSymm.inv.eq]
      have h := congrArg (EE.pair (emptyMetric p)⁻¹) ec
      rw [EE.pair_add, e, EE.pair_smul, (wallPair hp).trace_metric] at h
      linear_combination h/2
    change Coord.div emptyMetric (cross w) p = _
    rw [cross, div_add (smooth_dyad pulse_smooth hw) (smooth_dyad hw pulse_smooth),
      div_dyad pulse_smooth hw, div_dyad hw pulse_smooth,
      time_parallel hg, EE.pair_zero, zero_smul, zero_add, Matrix.transpose_zero,
      Matrix.zero_mulVec, add_zero]
    change Cᵀ *ᵥ (emptyMetric p)⁻¹ *ᵥ unitTime + EE.pair (emptyMetric p)⁻¹ C • unitTime = _
    rw [time_inv hg, et, htrace]
    module

variable [Canvas.API]

lemma body_div (hp : rad (sp p) = π / 2) :
    tangent (dz p) (Coord.div emptyMetric body p) = 0 := by
  have hg := empty_metric hp.le
  have ht := tensor_dyad (pulse_smooth (p := p))
  have hn := tensor_dyad (dz_smooth (p := p))
  have h₁ := (ht.const_smul 5).smooth
  have h₂ := (hn.const_smul (-1)).smooth
  rw [body, div_add (hg.smooth.add h₁) h₂, div_add hg.smooth h₁, div_metric hg,
    div_const_smul hg ht, div_const_smul hg hn,
    div_dyad pulse_smooth pulse_smooth, div_dyad dz_smooth dz_smooth, time_parallel hg,
    (wallPair hp).normal_inv, normal_geodesic hp]
  simp [EE.pair_zero, tangent_self]

lemma stress_div (hp : rad (sp p) = π / 2) (hy : Smooth Y p) (F : ℝ)
    (hf : KV.lie emptyMetric Y p = (2 * F) • emptyMetric p) :
    tangent (dz p) (Coord.div emptyMetric (stress Y) p) =
      tangent (dz p) (F • unitTime) := by
  obtain ⟨ha, hx⟩ := cross_div hp hy F hf
  have hg := empty_metric hp.le
  have hb := tensor_body (past_wall hp.le)
  have hsm : Smooth (lapse Y • body) p := (smooth_lapse hy).smul hb.smooth
  have he : unitTime ⬝ᵥ (emptyMetric p)⁻¹ *ᵥ dLapse Y p = -F := by
    rw [swap hg.isSymm.inv, time_inv hg, neg_dotProduct, ha]
  change tangent (dz p) (Coord.div emptyMetric
    (cross (lower emptyMetric Y) + lapse Y • body) p) = _
  rw [div_add (smooth_cross (smooth_lower hg.smooth hy)) hsm, hx,
    div_smul hg hb (smooth_lapse hy), show (fun i => pd i (lapse Y) p) = dLapse Y p from rfl,
    body_apply, Matrix.add_mulVec,
    Matrix.add_mulVec, lower_raise hg, Matrix.smul_mulVec, dyad_mulVec, he,
    Matrix.smul_mulVec, dyad_mulVec]
  simp only [map_add, map_smul, body_div hp, tangent_self, map_sub]
  module

end Divergence

/-! ### Choice and column profiles -/

section Choice

variable [KV.CanvasAPI]

/-- Choose the Killing fields. -/
def killers : Coeff →ₗ[ℝ] Vec :=
  KV.CanvasAPI.killing.choose

/-- The associated scale factors. -/
def scale : Coeff → V 4 → ℝ :=
  KV.CanvasAPI.killing.choose_spec.choose

structure GoodKilling (b : Coeff) (p : V 4) : Prop where
  smooth : Smooth (killers b) p
  smooth_scale : Smooth (scale b) p
  lie : KV.lie emptyMetric (killers b) p = (2 * scale b p) • emptyMetric p
  normal : dz p ⬝ᵥ killers b p = scale b p * z p

@[instance_reducible]
def columns : Columns where
  profile := stressLinear.comp killers

attribute [local instance] columns

lemma goodKilling (hp : rad (sp p) < π) (b : Coeff) : GoodKilling b p := by
  have e (q : V 4) (hq : rad (sp q) < π) :=
    KV.CanvasAPI.killing.choose_spec.choose_spec.1 b q hq
  refine ⟨(around hp).mono fun q hq => (e q hq).1, (around hp).mono fun q hq => (e q hq).2.1,
    (e p hp).2.2.1, ?_⟩
  have he : fderiv ℝ z p (killers b p) = scale b p * z p := (e p hp).2.2.2
  erw [fderiv_apply_eq_sum_pd z] at he
  rw [dotProduct_comm]
  exact he

lemma profile_def (b : Coeff) : profile b = stress (killers b) := rfl

lemma drift (hp : rad (sp p) < π) (b : Coeff) :
    Smooth (killers b) p ∧ Drift (killers b) p := by
  have h := goodKilling hp b
  exact ⟨h.smooth, scale b p, h.normal, h.lie⟩

lemma tangent_killer (hp : rad (sp p) = π / 2) (b : Coeff) :
    dz p ⬝ᵥ killers b p = 0 := by
  rw [(goodKilling (past_wall hp.le) b).normal, z_wall hp, mul_zero]

/-- Leakage term in a collar; takes care of projecting to divergence
along the wall itself. -/
def leakage (b : Coeff) (q : V 4) : V 4 := scale b q • unitTime

variable [Canvas.EmptyAPI]

lemma leak_profile (hp : rad (sp p) < π) (hn : sp p ≠ 0)
    (hg : MetricHere emptyMetric p) (b : Coeff) :
    tangent (dz p) (profile b p *ᵥ (emptyMetric p)⁻¹ *ᵥ dz p) =
      z p • tangent (dz p) (leakage b p) := by
  rw [normal_inv hg hn, profile_def, stress_normal hg hn, (goodKilling hp b).normal,
    map_add, map_smul, map_smul, tangent_self, smul_zero, add_zero,
    leakage, map_smul, smul_smul, mul_comm]

variable [CoreAPI]

lemma wall_profile (hp : rad (sp p) = π / 2) (b : Coeff) :
    profile b p *ᵥ dz p = 0 ∧ EE.pair (emptyMetric p)⁻¹ (profile b p) = 0 := by
  rw [profile_def, stress_normal (empty_metric hp.le) (sp_wall hp),
    tangent_killer hp, (wallPair hp).unit, trace_stress hp]
  simp

lemma strict (b : Coeff) (hb : b ≠ 0) :
    ∃ x : V 3, rad x = π / 2 ∧ 0 < reading b (killers b) (tx 0 x) := by
  by_contra h
  apply hb
  apply KV.CanvasAPI.killing.choose_spec.choose_spec.2 b
  intro q h₀ hq
  by_contra hy
  apply h
  refine ⟨sp q, hq, ?_⟩
  rw [← h₀, tx_sp, h₀, reading, profile_def]
  exact stress_pos hq hy

variable [Canvas.API]

omit [CoreAPI] in
lemma tensor_profile (hp : rad (sp p) < π) (b : Coeff) :
    IsTensor (profile b) p :=
  tensor_stress hp (goodKilling hp b).smooth

lemma face_profile (hp : rad (sp p) = π / 2) (b : Coeff) :
    Face (profile b) (profile b) (leakage b) p := by
  have hi := past_wall hp.le
  have ht := tensor_profile hi b
  refine ⟨hp, ht, ht, (goodKilling hi b).smooth_scale.continuousAt.smul continuousAt_const,
    Eventually.of_forall fun _ hq => ⟨rfl, wall_profile hq b⟩, ?_⟩
  filter_upwards [around hi, around_sp (sp_wall hp), (empty_metric hp.le).eventually]
    with q hq hn hg
  exact leak_profile hq hn hg b

variable [CurvatureAPI]

lemma div_profile (hp : rad (sp p) = π / 2) (b : Coeff) :
    tangent (dz p) (Coord.div emptyMetric (profile b) p - leakage b p) = 0 := by
  have h := goodKilling (past_wall hp.le) b
  rw [map_sub, profile_def, stress_div hp h.smooth _ h.lie, leakage, sub_self]

/-- Add the third-order coefficient to a solution through fourth
order; this starts the induction at resonance. -/
lemma Layer.first (l : Layer 5 g p) (b : Coeff) :
    Layer 4 (g + weight 3 (profile b)) p :=
  l.launch (face_profile l.wall b) (div_profile l.wall b)

end Choice

/-! ### Flux of a time cutoff

Suppose our perturbation h equals z³P modulo z⁴, for P giving
a boundary stress with the trace, tangency and divergence properties.
Then f(time)·h equals z³(f(time)·P) at the same order. Use `Face.flux`
to compute the mixed defect at fourth order; since P is already a
good stress, the result is proportional to f′.
-/

def clock (f : ℝ → ℝ) (p : V 4) : ℝ := f (p 0)

section Flux

variable {f : ℝ → ℝ}

lemma smooth_clock (hf : ContDiff ℝ ∞ f) : Smooth (clock f) p :=
  smooth_of (hf.comp (show ContDiff ℝ ∞ (fun q : V 4 => q 0) by fun_prop))

lemma pd_clock (hf : ContDiff ℝ ∞ f) :
    (fun i => pd i (clock f) p) = deriv f (p 0) • unitTime := by
  have hd := hf.differentiable (by simp) (p 0)
  funext i
  change pd i (f ∘ fun q => q 0) p = _
  erw [pd_comp hd (differentiableAt_apply 0 p), pd_proj]
  induction i using Fin.cases
  · simp [unitTime]
  · rename_i j
    simp [unitTime, Ne.symm (Fin.succ_ne_zero j)]

variable {P h : Tensor} {F : Vec}

lemma Face.smul (w : Face h P F p) {a : V 4 → ℝ} (ha : Smooth a p) :
    Face (a • h) (a • P) (a • F) p := by
  refine ⟨w.wall, w.tensor.smul ha, w.extension.smul ha,
    ha.continuousAt.smul w.continuous, ?_, ?_⟩
  · filter_upwards [w.on_wall] with q hw hq
    obtain ⟨e, tan, trace⟩ := hw hq
    change a q • h q = a q • P q ∧
      (a q • P q) *ᵥ dz q = 0 ∧ EE.pair (emptyMetric q)⁻¹ (a q • P q) = 0
    rw [e, Matrix.smul_mulVec, tan, EE.pair_smul, trace]
    simp
  · filter_upwards [w.leak] with q hq
    change tangent (dz q) ((a q • P q) *ᵥ (emptyMetric q)⁻¹ *ᵥ dz q) =
      z q • tangent (dz q) (a q • F q)
    rw [Matrix.smul_mulVec, map_smul, hq, map_smul, smul_comm]

lemma Face.of_lead [Canvas.API] (w : Face P P F p) (hh : IsTensor h p)
    (hd : Thick 4 (h - weight 3 P) p) :
    ∃ H, Face H P F p ∧ h =ᶠ[𝓝 p] weight 3 H := by
  let U := peel 4 (h - weight 3 P)
  have hu : IsTensor U p := hd.tensor_peel (hh.sub (weight_tensor w.tensor))
  have hH : IsTensor (P + z • U) p := w.tensor.add (hu.smul smooth_z)
  refine ⟨_, ⟨w.wall, hH, w.extension, w.continuous, ?_, w.leak⟩, ?_⟩
  · filter_upwards [w.on_wall] with q hw hq
    refine ⟨?_, (hw hq).2⟩
    change P q + z q • U q = P q
    rw [z_wall hq, zero_smul, add_zero]
  · filter_upwards [hd.split] with q hq
    rw [Pi.sub_apply, weight, sub_eq_iff_eq_add'] at hq
    rw [hq, pow_succ _ 3, mul_smul, ← smul_add]
    rfl

variable [Canvas.EmptyAPI] [CoreAPI]

lemma dot_tangent (hp : rad (sp p) = π / 2) {y : V 4} (hy : dz p ⬝ᵥ y = 0) (v : V 4) :
    tangent (dz p) v ⬝ᵥ y = v ⬝ᵥ y := by
  rw [tangent_apply, (wallPair hp).unit, one_smul, sub_dotProduct, smul_dotProduct,
    hy, smul_zero, sub_zero]

lemma Face.div_clock (w : Face P P F p) (hf : ContDiff ℝ ∞ f)
    (ht : tangent (dz p) (Coord.div emptyMetric P p - F p) = 0) :
    tangent (dz p) (Coord.div emptyMetric (clock f • P) p - (clock f • F) p) =
      (-deriv f (p 0)) • tangent (dz p) (P p *ᵥ unitTime) := by
  have hg := empty_metric w.wall.le
  rw [div_smul hg w.extension (smooth_clock hf), pd_clock hf, Matrix.mulVec_smul,
    time_inv hg, Matrix.mulVec_smul, Matrix.mulVec_neg, add_sub_right_comm]
  have e : (clock f • F) p = clock f p • F p := rfl
  rw [e, ← smul_sub, map_add, map_smul, ht, smul_zero, zero_add,
    map_smul, map_neg, smul_neg, neg_smul]

variable [Canvas.API]

/-- Flux law, local at a wall point. -/
theorem Face.flux_clock (w : Face P P F p)
    (ht : tangent (dz p) (Coord.div emptyMetric P p - F p) = 0)
    (hh : IsTensor h p) (hd : Thick 4 (h - weight 3 P) p)
    (hf : ContDiff ℝ ∞ f) {y : V 4} (hy : dz p ⬝ᵥ y = 0) :
    let k := lin emptyMetric (clock f • h)
    Thick 4 k p ∧
      dz p ⬝ᵥ ((emptyMetric p)⁻¹ *ᵥ (peel 4 k p *ᵥ y)) =
        -(3 / 2) * deriv f (p 0) * (P p *ᵥ y) 0 := by
  obtain ⟨H, hH, e⟩ := w.of_lead hh hd
  have e' : clock f • h =ᶠ[𝓝 p] weight 3 (clock f • H) := by
    filter_upwards [e] with q hq
    change clock f q • h q = z q ^ 3 • clock f q • H q
    rw [hq, weight, smul_comm]
  obtain ⟨h₄, he⟩ := (hH.smul (smooth_clock hf)).flux e'
  rw [w.div_clock hf ht, smul_smul, mul_neg, ← neg_mul] at he
  have hg := empty_metric w.wall.le
  have hs := h₄.symm_peel (CoreAPI.tensor_lin hg (hh.smul (smooth_clock hf)))
  refine ⟨h₄, ?_⟩
  rw [swap hg.isSymm.inv, (wallPair w.wall).normal_inv, swap hs,
    ← dot_tangent w.wall hy, he, smul_dotProduct, dot_tangent w.wall hy,
    ← swap w.extension.isSymm, unit_dot, smul_eq_mul]

end Flux

/-! ### Assembly -/

lemma near_zone {T : ℝ} (hp : |p 0| < T) : ∀ᶠ q in 𝓝 p, |q 0| < T :=
  (continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds hp)

attribute [local instance] columns

variable [KV.CanvasAPI] [Canvas.API] [Canvas.EmptyAPI]

lemma profile_order {h : Tensor} {b : Coeff} {T : ℝ}
    (hh : ∀ p ∈ zone T, IsTensor h p ∧ Lead h b p)
    (hp : p ∈ zone T) : Thick 4 (h - weight 3 (profile b)) p := by
  have hi := past_wall hp.2
  have hs := (hh p hp).1.sub (weight_tensor (j := 3) (tensor_profile hi b))
  refine Thick.of_wall hs.smooth hi ?_
  filter_upwards [near_zone hp.1] with q hT hq
  exact (hh q ⟨hT, hq.le⟩).2 hq

variable [CoreAPI] [CurvatureAPI]

theorem exhibits : Exhibits killers where
  killing b p hp := drift (past_wall hp) b
  test b p hp := ⟨tensor_profile (past_wall hp.le) b, stress_nonneg hp (killers b)⟩
  strict := strict
  flux {h b T} hh {f} hf := by
    let k := lin emptyMetric (clock f • h)
    refine ⟨peel 4 k, ?_⟩
    intro p hp
    have ht := (hh p hp).1
    have hg := empty_metric hp.2
    have hk : IsTensor k p := CoreAPI.tensor_lin hg (ht.smul (smooth_clock hf))
    rcases lt_or_eq_of_le hp.2 with hi | hw
    · have hd : Thick 4 k p := .of_ne hk.smooth (z_pos hi).ne'
      exact ⟨hd.tensor_peel hk, hd.smul_peel.symm, fun e => (hi.ne e).elim⟩
    · obtain ⟨hd, he⟩ := (face_profile hw b).flux_clock (div_profile hw b)
        ht (profile_order hh hp) hf (tangent_killer hw b)
      exact ⟨hd.tensor_peel hk, hd.smul_peel.symm, fun _ => he⟩

theorem columnLaw : ColumnLaw :=
  ⟨killers, exhibits⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Launch.WC.WallJet.columns
  SmoothBranching.ADS.Launch.WC.WallJet.columnLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.WallJet
