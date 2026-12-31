module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryChargeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Conservation and coadjoint action on charges

For a stress τ satisfying the cylinder Ward identities and CKV Y, use the
divergence-free current X = g⁻¹ τ Y. We test it against dφ, where φ is any
transition function from 1 to 0 within the domain slab. The flux equals
the cut charge. Conformal covariance, applied to the same flux in two
markings, then identifies the coadjoint action.

See ADb4.1. Also the charge estimate in C⁰, time reversal and the infinitesimal
response computation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Charge

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

open SmoothBranching.Extensions
open scoped TensorRing.Gen

open _root_.Set _root_.Filter MeasureTheory
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

/-! ## Divergence identity in coordinates -/

section
variable {n : ℕ} {g T : V n → Mat n n} {x : V n}

def density (A : Mat n n) := Real.sqrt |A.det|

lemma cd_density (hg : Coord.IsMetricAt 1 g x) : ContDiffAt ℝ 1 (density ∘ g) x :=
  (((hg.contDiffAt.matrix_det.pow 2).sqrt (pow_ne_zero 2 hg.det_ne)).sqrt
    (Real.sqrt_pos.mpr (sq_pos_of_ne_zero hg.det_ne)).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ => congrArg Real.sqrt (Real.sqrt_sq_eq_abs _).symm)

lemma pd_density (hg : Coord.IsMetricAt 1 g x) (i) :
    pd i (density ∘ g) x = density (g x) * ((g x)⁻¹ * pd i g x).trace / 2 := by
  let d := density ∘ g
  let e := fun y => (g y).det
  have hp : 0 < d x := Real.sqrt_pos.mpr (abs_pos.mpr hg.det_ne)
  have sq' (y) : d y ^ 2 = |e y| := Real.sq_sqrt (abs_nonneg _)
  have eq : d*d*(d*d) = e*e := by ext y; simp only [Pi.mul_apply, Pi.pow_apply, ← sq, sq' y, sq_abs]
  have a := congrArg (fun f => pd i f x) eq
  have dd := (cd_density hg).differentiableAt one_ne_zero
  have dg := hg.contDiffAt.differentiableAt one_ne_zero
  have de : DifferentiableAt ℝ e x := dg.matrix_det
  rw [pd_mul (dd.mul dd) (dd.mul dd), pd_mul dd dd, pd_mul de de, pd_det dg hg.det_ne,
    Pi.mul_apply] at a
  have b : d x * d x * (d x * d x) = e x * e x := congrFun eq x
  apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne')
  dsimp [d, e] at a b ⊢
  linear_combination a/4 - (((g x)⁻¹ * pd i g x).trace / 2)*b

lemma current_div {Y : V n → V n}
    (hg : Coord.IsMetricAt 1 g x) (hs : (T x).IsSymm)
    (dt : DifferentiableAt ℝ T x) (dy : DifferentiableAt ℝ Y x) :
    ∑ i, pd i (fun y => (density ∘ g) y • ((g y)⁻¹ *ᵥ T y *ᵥ Y y)) x i =
    density (g x) * (Coord.div g T x ⬝ᵥ Y x +
      ((g x)⁻¹ * T x * (g x)⁻¹ * KV.lie g Y x).trace / 2) := by
  have dg := hg.contDiffAt.differentiableAt one_ne_zero
  have dd := (cd_density hg).differentiableAt one_ne_zero
  have di := dg.matrix_inv hg.det_ne
  have dv := dt.matrix_mulVec dy
  simp only [pd_fun_smul dd (di.matrix_mulVec dv), pd_density hg, pd_matrix_mulVec di dv,
    pd_matrix_inv dg hg.det_ne, pd_matrix_mulVec dt dy]
  have iv (i j) : ∑ k, (g x)⁻¹ i k * g x k j = if i = j then 1 else 0 :=
    congrArg (fun A : Mat n n => A i j)
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_ne))
  erw [KV.lie, fderiv_apply_eq_sum_pd g x (Y x)]
  simp only [Coord.div, Coord.nabla, Coord.christ, Function.comp_apply,
    Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply,
    jacmat_apply, Matrix.sum_apply, Matrix.smul_apply]
  tensor_ring! [hg.isSymm.apply, hg.isSymm.inv.apply, hs.apply,
    fun i => (pd_symm hg.eventually_isSymm i).apply, iv]

end

abbrev vol : Measure cyl := volume.prod area2

lemma volume_cyl : IsVol cyl (density ∘ cylMetric) vol := by
  convert isVol_line.prod (sph.isVol (n := 2)) using 1
  funext q
  have a (v w) : vprod 1 2 v ⬝ᵥ cylMetric q *ᵥ vprod 1 2 w =
      v.1 ⬝ᵥ (-1 : Mat 1 1) *ᵥ w.1 + v.2 ⬝ᵥ sph.round q.2 *ᵥ w.2 := by
    rw [← bil, bil_cylMetric, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    rw [dotProduct, Fin.sum_univ_one]
    rfl
  have hp := Real.sqrt_pos.mp (sph.dens_pos q.2)
  rw [Function.comp_apply, density, det_of_vprod_dot _ _ _ a, Matrix.det_fin_one]
  simp [sph.dens, abs_of_pos hp]

lemma density_pull (A P : Mat 3 3) :
    density (pull A P) = density A * |P.det| := by
  rw [density, det_pull, abs_mul, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm, density]

lemma raise_pull (g T P : Mat 3 3) {Q : Mat 3 3} (hq : P * Q = 1) :
    (pull g P)⁻¹ * pull T P = Q * (g⁻¹ * T) * P := by
  rw [pull, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hq,
    ← Matrix.transpose_nonsing_inv, Matrix.inv_eq_right_inv hq]
  simp only [mul_assoc]
  rw [← mul_assoc Qᵀ Pᵀ, ← Matrix.transpose_mul, hq, Matrix.transpose_one, one_mul]

variable {τ : cyl → Mat 3 3} {x : ChargeVec} {f : cyl → ℝ}

/-- Flux integrand: the current acts on a scalar function. -/
def flux (τ : cyl → Mat 3 3) (x : ChargeVec) (f : cyl → ℝ) (q : cyl) : ℝ :=
  (jac cyl line f q *ᵥ (((cylMetric q)⁻¹ * τ q) *ᵥ ckv x q)) 0

section
variable {e : OpenPartialHomeomorph cyl (V 3)} {q : cyl}

def lift (τ : cyl → Mat 3 3) (x : ChargeVec) (e : OpenPartialHomeomorph cyl (V 3))
    (z : V 3) : V 3 :=
  (cyl.inChart cylMetric e z)⁻¹ *ᵥ cyl.inChart τ e z *ᵥ KV.vector cyl e (ckv x) z

lemma flux_chart (he : IsChart cyl 1 e) (hq : q ∈ e.source) (hf : CdAt cyl line 1 f q) :
    fderiv ℝ (f ∘ e.symm) (e q) (lift τ x e (e q)) = flux τ x f q := by
  have ha : CdAt cyl line 1 f (e.symm (e q)) := (e.left_inv hq).symm ▸ hf
  calc
    _ = (jac (flat 3) line (f ∘ e.symm) (e q) *ᵥ lift τ x e (e q)) 0 := by
      rw [jac_mulVec]; rfl
    _ = _ := by
      have h := he.jac_left_inv hq
      rw [jac_comp _ ha (he.symm_cdAt (e.map_source hq))]
      simp only [lift, KV.vector, flux, Mfd.inChart, Mfd.pullback, e.left_inv hq,
        Matrix.mulVec_mulVec]
      rw [← mul_assoc _ (pull _ _), raise_pull _ _ _ h]
      simp only [Matrix.mul_assoc, h, mul_one]
      rw [← mul_assoc (jac (flat 3) cyl _ _) (jac cyl (flat 3) _ _), h, one_mul]

variable [KV.API]

lemma continuousAt_flux (ht : cyl.TensorAt 0 τ q) (hf : Cd cyl line 1 f) :
    ContinuousAt (flux τ x f) q := by
  let e := cyl.chart q
  have he : IsChart cyl ∞ e := reg_cyl.isChart q
  have h1 := he.of_le (show 1 ≤ ∞ by decide)
  have hq : q ∈ e.source := cyl.mem _
  have hy := KV.API.isCK_ckv x he _ (e.map_source hq)
  have hg := (isMetricAt_cylMetric 0 q).inChart (he.of_le (by decide)) hq
  have hc : ContDiffAt ℝ 0 (lift τ x e) (e q) :=
    hg.inv_contDiffAt.matrix_mulVec ((ht.inChart (he.of_le (by decide)) hq).matrix_mulVec
      (hy.1.of_le (by decide)))
  have cd : ContDiffAt ℝ 1 (f ∘ e.symm) (e q) := (cdAt_iff_contDiffAt (flat 3) line).mp
    ((hf _).comp _ (h1.symm_cdAt (e.map_source hq)))
  exact (((cd.continuousAt_fderiv one_ne_zero).clm_apply hc.continuousAt).comp
    (e.continuousAt hq)).congr (Filter.eventually_of_mem (e.open_source.mem_nhds hq)
      fun _ hp => flux_chart h1 hp (hf _))

variable [CurvatureAPI] {D : Set cyl} {k : ℕ∞ω}

def densLift (τ : cyl → Mat 3 3) (x : ChargeVec) (e : OpenPartialHomeomorph cyl (V 3))
    (z : V 3) := density (cyl.inChart cylMetric e z) • lift τ x e z

/-- The densitized current in chart coordinates has zero divergence. -/
lemma div_densLift (he : IsChart cyl ∞ e) (hq : q ∈ e.source)
    (ht : IsStress k D τ) (hk : 1 ≤ k) (hd : q ∈ D) (x) :
    ContDiffAt ℝ 1 (densLift τ x e) (e q) ∧ ∑ i, pd i (densLift τ x e) (e q) i = 0 := by
  have hg := isMetricAt_cylMetric 1 q
  have he₁ := he.of_le (show 1 ≤ ∞ by decide)
  have he₂ := he.of_le (show 1 + 1 ≤ ∞ by decide)
  have tt := (ht.tensorAt q hd).of_le hk
  have cg := hg.inChart he₂ hq
  have ct := tt.inChart he₂ hq
  obtain ⟨cy, hy⟩ := KV.API.isCK_ckv x he _ (e.map_source hq)
  refine ⟨(cd_density cg).smul (cg.inv_contDiffAt.matrix_mulVec
    (ct.matrix_mulVec (cy.of_le (by decide)))), ?_⟩
  have s : (cyl.inChart τ e (e q)).IsSymm := by
    rw [Mfd.inChart, Mfd.pullback, e.left_inv hq]
    exact (ht.symm q hd).pull _
  have tr : ((cyl.inChart cylMetric e (e q))⁻¹ * cyl.inChart τ e (e q)).trace = 0 := by
    have a := he₁.jac_left_inv hq
    rw [Mfd.inChart, Mfd.pullback, Mfd.inChart, Mfd.pullback, e.left_inv hq,
      raise_pull _ _ _ a, Matrix.trace_mul_comm, ← mul_assoc, a, one_mul, ht.trace q hd]
  refine (current_div cg s (ct.differentiableAt one_ne_zero)
    (cy.differentiableAt (by decide))).trans ?_
  rw [hg.div_inChart tt he₁ hq (he₂.symm_cdAt (e.map_source hq)), ht.div q hd, hy,
    Matrix.mul_smul, mul_assoc (_ * _), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr cg.det_ne),
    mul_one, Matrix.trace_smul, tr]
  simp

end

/-! ## Testing against compactly supported functions -/

lemma integral_div {F : V 3 → V 3} (h : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∫ z, ∑ i, pd i F z i = 0 := by
  have hg := h.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hi (i) : Integrable (pd i F) :=
    Integrable.apply_continuousLinearMap
      ((h.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)) _
  have he (i) : ∫ z, pd i F z = 0 := by
    have a := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := fun _ => (1 : ℝ)) (g := F) (v := Pi.single i 1) (μ := volume)
      (by simp) (by simp only [one_smul]; exact hi i) (by simpa using hg)
      (fun _ _ => differentiableAt_const _) (fun _ _ => h.differentiable one_ne_zero _)
    simpa [pd] using a
  let L (i) : V 3 →L[ℝ] ℝ := .proj i
  refine (integral_finsetSum Finset.univ (fun i _ => (L i).integrable_comp (hi i))).trans ?_
  exact Finset.sum_eq_zero fun i _ => ((L i).integral_comp_comm (hi i)).trans (by rw [he, map_zero])

lemma flux_const {q : cyl} {c : ℝ} (he : f =ᶠ[𝓝 q] fun _ => c) : flux τ x f q = 0 := by
  rw [flux, jac_congr he, jac_const, Matrix.zero_mulVec]
  rfl

lemma flux_zero {q : cyl} (he : q ∉ tsupport f) : flux τ x f q = 0 :=
  flux_const (notMem_tsupport_iff_eventuallyEq.mp he)

lemma target (p : cyl) (z) : z ∈ (cyl.chart p).target :=
  ⟨trivial, trivial, trivial⟩

lemma diff_test (hf : Cd cyl line 1 f) (p : cyl) (z) :
    DifferentiableAt ℝ (f ∘ (cyl.chart p).symm) z :=
  ((cdAt_iff_contDiffAt (flat 3) line).mp
    ((hf _).comp _ ((cyl.isChart p).symm_cdAt (target p z)))).differentiableAt one_ne_zero

lemma flux_sub {g} (hf : Cd cyl line 1 f) (hg : Cd cyl line 1 g) (τ x) :
    flux τ x (f - g) = flux τ x f - flux τ x g := by
  funext q
  have a := cyl.isChart q
  have b := cyl.mem q
  rw [Pi.sub_apply, ← flux_chart (f := f-g) a b ((hf.sub hg) q), ← flux_chart a b (hf q),
    ← flux_chart a b (hg q), Pi.sub_comp, fderiv_sub (diff_test hf q _) (diff_test hg q _)]
  rfl

section
variable [KV.API] {D : Set cyl} {k : ℕ∞ω}

lemma int_flux {K : Set cyl} (ht : IsStress k D τ)
    (hc : IsCompact K) (hd : K ⊆ D) (hf : Cd cyl line 1 f)
    (hz : ∀ q ∉ K, flux τ x f q = 0) :
    Integrable (flux τ x f) vol := by
  have c : Continuous (flux τ x f) := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases h : q ∈ K
    · exact continuousAt_flux ((ht.tensorAt q (hd h)).of_le bot_le) hf
    · exact continuousAt_const.congr ((hc.isClosed.isOpen_compl.eventually_mem h).mono
        fun _ h => (hz _ h).symm)
  exact c.integrable_of_hasCompactSupport (.of_support_subset_isCompact hc fun q h =>
    not_not.mp fun hn => h (hz q hn))

variable [CurvatureAPI]

lemma ibp_chart (ht : IsStress k D τ) (hk : 1 ≤ k) {p : cyl} (x)
    (hf : Cd cyl line 1 f) (hc : HasCompactSupport f)
    (hd : tsupport f ⊆ D) (hp : tsupport f ⊆ (cyl.chart p).source) :
    ∫ q, flux τ x f q ∂vol = 0 := by
  let e := cyl.chart p
  let F := fun z => (f ∘ e.symm) z • densLift τ x e z
  have localEq (z) : ContDiffAt ℝ 1 F z ∧ ∑ i, pd i F z i =
      chartDens cyl (density ∘ cylMetric) p z • flux τ x f (e.symm z) := by
    by_cases h : e.symm z ∈ tsupport f
    · have he : IsChart cyl ∞ e := reg_cyl.isChart p
      have eq := e.right_inv (target p z)
      have he1 := he.of_le (show 1 ≤ ∞ by decide)
      obtain ⟨cg, hg⟩ := div_densLift he (hp h) ht hk (hd h) x
      rw [eq] at cg hg
      have cf : ContDiffAt ℝ 1 (f ∘ e.symm) z :=
        (cdAt_iff_contDiffAt (flat 3) line).mp ((hf _).comp _ (he1.symm_cdAt (target p z)))
      refine ⟨cf.smul cg, ?_⟩
      simp only [F, pd_fun_smul (cf.differentiableAt one_ne_zero) (cg.differentiableAt one_ne_zero),
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hg, mul_zero, add_zero]
      have dc : chartDens cyl (density ∘ cylMetric) p z = density (cyl.inChart cylMetric e z) :=
        (density_pull _ _).symm
      rw [← flux_chart he1 (hp h) (hf _), eq, fderiv_apply_eq_sum_pd, dc]
      simp only [densLift, Pi.smul_apply]
      tensor_ring!
    · have hn : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(e.symm.continuousAt (target p z)).eventually
          (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
        simp [F, hy]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hn, ?_⟩
      simp [hn.pd_eq, flux_zero h, pd_const]
  have Fc : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.image_of_continuousOn (e.continuousOn.mono hp))
    intro z hz
    refine ⟨_, subset_tsupport _ ?_, e.right_inv (target p z)⟩
    exact fun h => hz (by simp [F, h])
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (cyl.chart p).source)
      (fun q h => flux_zero (mt (@hp q) h)),
    (volume_cyl.change_chart p).integral, eq_univ_of_forall (target p), setIntegral_univ]
  exact (integral_congr_ae (ae_of_all _ fun z => (localEq z).2.symm)).trans
    (integral_div (contDiff_iff_contDiffAt.mpr fun z => (localEq z).1) Fc)

/-- Globalize by compact induction: split the test by cutoff. -/
lemma ibp (ht : IsStress k D τ) (hk : 1 ≤ k) (x)
    (hf : Cd cyl line 1 f) (hc : HasCompactSupport f) (hd : tsupport f ⊆ D) :
    ∫ q, flux τ x f q ∂vol = 0 := by
  let P (K : Set cyl) := ∃ U, K ⊆ U ∧ IsOpen U ∧ U ⊆ D ∧
    ∀ g, Cd cyl line 1 g → HasCompactSupport g → tsupport g ⊆ U → ∫ q, flux τ x g q ∂vol = 0
  suffices P (tsupport f) from by
    obtain ⟨_, hs, _, _, H⟩ := this
    exact H _ hf hc hs
  have loc (p : cyl) : P ((cyl.chart p).source ∩ D) :=
    ⟨_, subset_rfl, (cyl.chart p).open_source.inter ht.isOpen, inter_subset_right,
      fun _ hg hgc hs => ibp_chart ht hk x hg hgc (hs.trans inter_subset_right)
        (hs.trans inter_subset_left)⟩
  have mono {s t} (hs : s ⊆ t) : P t → P s := fun ⟨_, h, h'⟩ => ⟨_, hs.trans h, h'⟩
  refine hc.induction_on (p := P) (mono (empty_subset _) (loc (Classical.arbitrary _)))
    (@mono) ?_ (fun p hp => ⟨_, mem_nhdsWithin_of_mem_nhds
      (inter_mem ((cyl.chart p).open_source.mem_nhds (cyl.mem p))
        (ht.isOpen.mem_nhds (hd hp))), loc p⟩)
  rintro s t ⟨U, hs, hu, hud, A⟩ ⟨V, ht', hv, hvd, B⟩
  refine ⟨_, union_subset_union hs ht', hu.union hv, union_subset hud hvd, ?_⟩
  intro g hg gc hs
  have sU : tsupport g \ V ⊆ interior U := by
    rw [hu.interior_eq]; exact fun _ h => (hs h.1).resolve_right h.2
  obtain ⟨u, cu, -, he, su⟩ := cyl.exists_cutoff (gc.isClosed.sdiff hv) sU
  let a := u * g
  have ca : Cd cyl line 1 a := cu.cd_one.mul hg
  have ac : HasCompactSupport a := gc.mul_left
  have sa : tsupport a ⊆ U := tsupport_mul_subset_left.trans su
  have sb : tsupport (g - a) ⊆ V := by
    intro q hq
    by_contra hn
    apply (not_congr notMem_tsupport_iff_eventuallyEq).mp (not_not.mpr hq)
    by_cases h : q ∈ tsupport g
    · filter_upwards [he q ⟨h, hn⟩] with p hp
      simp [a, hp]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with p hp
      simp [a, hp]
  have b := B (g - a) (hg.sub ca) (gc.sub ac) sb
  have gi := int_flux (x := x) ht gc (hs.trans (union_subset hud hvd)) hg (fun _ => flux_zero)
  have ai := int_flux (x := x) ht ac (sa.trans hud) ca (fun _ => flux_zero)
  rwa [flux_sub hg ca, integral_sub' gi ai, A _ ca ac sa, sub_zero] at b

end

/-! ## Recover a constant-time cut -/

structure Step (a b : ℝ) (f : cyl → ℝ) : Prop where
  cd : Cd cyl line 1 f
  left : ∀ q : cyl, q.1 < a → f q = 1
  right : ∀ q : cyl, b < q.1 → f q = 0

variable {a b t : ℝ}

def band (a b : ℝ) : Set cyl := {q | q.1 ∈ Icc a b}

lemma compact_band : IsCompact (band a b) := by
  change IsCompact (Prod.fst ⁻¹' Icc a b : Set cyl)
  simpa only [Set.prod_eq, preimage_univ, inter_univ] using (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ (X := (sph 2).carrier))

lemma Step.flux (hf : Step a b f) (q) (hq : q ∉ band a b) : flux τ x f q = 0 := by
  change ¬(a ≤ q.1 ∧ q.1 ≤ b) at hq
  rcases not_and_or.mp hq with h | h
  · exact flux_const ((continuousAt_fst.eventually (gt_mem_nhds (not_le.mp h))).mono hf.left)
  · exact flux_const ((continuousAt_fst.eventually (lt_mem_nhds (not_le.mp h))).mono hf.right)

def read (τ : cyl → Mat 3 3) (x : ChargeVec) (q : cyl) : ℝ :=
  bil (τ q) (Pi.single 0 1) (ckv x q)

lemma neg_read (τ x q) :
    flux τ x Prod.fst q = -read τ x q := by
  let X := ((cylMetric q)⁻¹ * τ q) *ᵥ ckv x q
  have h : cylMetric q *ᵥ X = τ q *ᵥ ckv x q := by
    rw [show X = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr (sliced_cylMetric q).det_ne)]
  rw [flux, jac_fst, fstMat_mulVec, read, bil, ← h, ← bil, bil_cylMetric_time, neg_neg]
  rfl

lemma flux_time {r : ℝ → ℝ} (hr : Cd line line 1 r) (τ x q) :
    flux τ x (r ∘ Prod.fst) q = -deriv r q.1 * read τ x q := by
  rw [flux, jac_comp _ (hr _) (cd_fst line.reg_one _), ← Matrix.mulVec_mulVec, jac_mulVec]
  change fderiv ℝ r q.1 (flux τ x Prod.fst q) = _
  rw [neg_read, fderiv_eq_smul_deriv]
  simp
  ring

lemma step_kernel (ht : t ∈ Ioo a b) {S : Set ℝ} (hs : S ∈ 𝓝 t) :
    ∃ k : ℝ → ℝ, Integrable k ∧ 0 ≤ k ∧ Function.support k ⊆ S ∧ (∫ t, k t) = 1 ∧
    ∃ g, Step a b g ∧ ∀ τ x q, flux τ x g q = k q.1 * read τ x q := by
  obtain ⟨u, hu, hn, he, hs⟩ := line.exists_cutoff (isClosed_singleton (x := t))
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr
      (inter_mem (isOpen_Ioo.mem_nhds ht) hs)))
  have hc : HasCompactSupport u := isCompact_Icc.of_isClosed_subset (isClosed_tsupport u)
    ((hs.trans inter_subset_left).trans Ioo_subset_Icc_self)
  have ui : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  let mass := ∫ t, u t
  have hm : 0 < mass := integral_pos_of_integrable_nonneg_nonzero hu.continuous ui
    (fun t => (hn t).1) (by rw [(he t rfl).self_of_nhds]; exact one_ne_zero)
  let k := fun t => u t / mass
  have ck : Continuous k := hu.continuous.div_const _
  have sk : Function.support k ⊆ Ioo a b ∩ S := fun t h =>
    hs (subset_tsupport _ (fun h' => h (by simp [k, h'])))
  have ke : (∫ t, k t) = 1 := (MeasureTheory.integral_div _ _).trans (div_self hm.ne')
  let r := fun t => 1 - ∫ s in a..t, k s
  have dr (s) : HasDerivAt r (-k s) s :=
    (intervalIntegral.integral_hasDerivAt_right (ck.intervalIntegrable a s)
      ck.stronglyMeasurable.stronglyMeasurableAtFilter ck.continuousAt).const_sub _
  have cd : Cd line line 1 r :=
    (cd_iff_contDiff line line).mpr (contDiff_one_iff_deriv.mpr
      ⟨fun s => (dr s).differentiableAt, ck.neg.congr (fun s => (dr s).deriv.symm)⟩)
  refine ⟨k, ui.div_const _, fun t => div_nonneg (hn t).1 hm.le, sk.trans inter_subset_right, ke,
    r ∘ Prod.fst, ⟨cd.comp (cd_fst line.reg_one), ?_, ?_⟩, ?_⟩
  · intro q h
    have z : (∫ s in Ioc q.1 a, k s) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
        (fun _ hs => not_not.mp fun hn => hs.2.not_gt (sk hn).1.1)).trans (integral_zero _ _)
    dsimp [r]
    rw [intervalIntegral.integral_of_ge h.le, z, neg_zero, sub_zero]
  · intro q h
    dsimp [r]
    rw [intervalIntegral.integral_of_le
      (ht.1.trans (ht.2.trans h)).le,
      setIntegral_eq_integral_of_forall_compl_eq_zero, ke, sub_self]
    exact fun _ hs => not_not.mp fun hn => hs ⟨(sk hn).1.1, ((sk hn).1.2.trans h).le⟩
  · intro τ x q
    rw [flux_time cd, (dr _).deriv, neg_neg]

lemma step_exists (ht : t ∈ Ioo a b) : ∃ f, Step a b f :=
  let ⟨_, _, _, _, _, f, h, _⟩ := step_kernel ht univ_mem
  ⟨f, h⟩

variable [KV.API] {k : ℕ∞ω} {D : Set cyl}

lemma continuousAt_read {q} (h : cyl.TensorAt 0 τ q) (x) : ContinuousAt (read τ x) q := by
  have a := (continuousAt_flux (x := x) h (cd_fst line.reg_one)).neg
  simpa [show -flux τ x Prod.fst = read τ x from funext fun _ => by simp [neg_read]] using a

section
variable [CurvatureAPI]

/-- Flux across any step equals the charge on any cut within the step interval.
Use IBP to replace the step by a narrow, monotone step in time only.
Now flux is simply a weighted average of charges near the cut. -/
lemma recover (ht : IsStress k D τ) (hk : 1 ≤ k) (hd : band a b ⊆ D)
    (hf : Step a b f) (hi : t ∈ Ioo a b) (x) :
    ∫ q, flux τ x f q ∂vol = charge τ t (ckv x) := by
  let Q := fun t => charge τ t (ckv x)
  have c : ContinuousAt Q t :=
    (show ContinuousOn Q (Icc a b) from
      continuousOn_integral_of_compact_support isCompact_univ
        (fun q h =>
          (continuousAt_read ((ht.tensorAt q (hd h.1)).of_le bot_le) x).continuousWithinAt)
        (fun _ _ _ h => False.elim (h trivial))).continuousAt (Icc_mem_nhds hi.1 hi.2)
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨u, ui, un, su, um, g, hg, he⟩ := step_kernel hi
    (c (Metric.closedBall_mem_nhds _ hε))
  have us {s} (hn : u s ≠ 0) : ‖Q s - Q t‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact su hn
  have ss : tsupport (f-g) ⊆ band a b := by
    refine closure_minimal ?_ compact_band.isClosed
    intro q h
    exact ⟨le_of_not_gt fun l => h (by rw [Pi.sub_apply, hf.left q l, hg.left q l, sub_self]),
      le_of_not_gt fun l => h (by rw [Pi.sub_apply, hf.right q l, hg.right q l, sub_self])⟩
  have fi := int_flux (x := x) ht compact_band hd hf.cd hf.flux
  have gi := int_flux (x := x) ht compact_band hd hg.cd hg.flux
  have e := ibp (f := f-g) ht hk x (hf.cd.sub hg.cd)
    (compact_band.of_isClosed_subset (isClosed_tsupport _) ss) (ss.trans hd)
  rw [flux_sub hf.cd hg.cd, integral_sub' fi gi, sub_eq_zero] at e
  have mass (r : ℝ) : (∫ s, u s * r) = r := by rw [integral_mul_const, um, one_mul]
  change ‖_ - Q t‖ ≤ _
  rw [e, integral_prod _ gi, ← mass (Q t), ← integral_sub gi.integral_prod_left (ui.mul_const _),
    zero_add, ← mass ε]
  apply norm_integral_le_of_norm_le (ui.mul_const _)
  refine ae_of_all _ fun s => ?_
  simp_rw [he, integral_const_mul]
  change ‖u s * Q s - _‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (un s)]
  by_cases h : u s = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (us h) (un _)

def record (g : ChargeVec → ℝ) : ChargeVec :=
  (g (.time 1),
    fun i => g (.rot (Pi.single i 1)),
    fun i => g (.boost (Pi.single i 1) 0),
    fun i => g (.boost 0 (Pi.single i 1)))

lemma conserve (ht : IsStress k D τ) (hk : 1 ≤ k) {s : ℝ}
    (hcov : ∀ q : cyl, q.1 ∈ uIcc s t → q ∈ D) :
    charges τ s = charges τ t := by
  obtain ⟨u, v, ho, _, hu, hv, h⟩ := generalized_tube_lemma
    (isCompact_Icc (a := s ⊓ t) (b := s ⊔ t)) isCompact_univ ht.isOpen (fun _ h => hcov _ h.1)
  obtain ⟨a, _, ha, hia, sa⟩ := exists_Icc_mem_subset_of_mem_nhds
    (ho.mem_nhds (hu (left_mem_Icc.mpr inf_le_sup)))
  obtain ⟨_, b, hb, hib, sb⟩ := exists_Icc_mem_subset_of_mem_nhds
    (ho.mem_nhds (hu (right_mem_Icc.mpr inf_le_sup)))
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at hia hib
  have j : uIcc s t ⊆ Ioo a b := fun _ h =>
    ⟨hia.1.trans_le h.1, h.2.trans_lt hib.2⟩
  have hd : band a b ⊆ D := by
    intro q hq
    refine h ⟨?_, hv trivial⟩
    rcases le_total q.1 (s ⊓ t) with l|l
    · exact sa ⟨hq.1, l.trans ha.2⟩
    rcases le_total (s ⊔ t) q.1 with r|r
    · exact sb ⟨hb.1.trans r, hq.2⟩
    exact hu ⟨l, r⟩
  obtain ⟨f, hf⟩ := step_exists (j left_mem_uIcc)
  exact congrArg record (funext fun x =>
    (recover ht hk hd hf (j left_mem_uIcc) x).symm.trans
    (recover ht hk hd hf (j right_mem_uIcc) x))

end

/-! ## Charge coordinates -/

lemma int_read (h : OnCut τ t) (x) :
    Integrable (fun n => read τ x (t,n)) area2 :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun n =>
      (continuousAt_read (h n) x).comp (continuousAt_const.prodMk_nhds continuousAt_id))
    (HasCompactSupport.of_compactSpace _)

def test (h : OnCut τ t) : ChargeVec →ₗ[ℝ] ℝ where
  toFun x := ∫ n, read τ x (t,n) ∂area2
  map_add' x y := by
    rw [← integral_add (int_read h _) (int_read h _)]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [read]
    rw [← bil_add_right]
    congr 1
    simp [ckv, ChargeVec.coeff, ChargeVec.coeff', smul_add, add_dotProduct,
      Matrix.mulVec_add, ← tx_add]
    congr 1 <;> abel
  map_smul' r x := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [read]
    rw [← bil_smul_right]
    congr 1
    simp [ckv, ChargeVec.coeff, ChargeVec.coeff', add_dotProduct,
      Matrix.mulVec_add, Matrix.mulVec_smul, ← tx_smul]
    congr 1
    · ring
    · module

lemma pairing (h : OnCut τ t) (x : ChargeVec) :
    charge τ t (ckv x) = x.pair (charges τ t) := by
  let e : Fin 3 → V 3 := fun i => Pi.single i 1
  have w : x.1 • ChargeVec.time 1 + (∑ i, x.2.1 i • ChargeVec.rot (e i)) +
      (∑ i, x.2.2.1 i • ChargeVec.boost (e i) 0) +
      (∑ i, x.2.2.2 i • ChargeVec.boost 0 (e i)) = x := by
    ext <;> simp [ChargeVec.time, ChargeVec.rot, ChargeVec.boost, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, e, Pi.single_apply]
  have a := (congrArg (test h) w).symm
  simp only [map_add, map_sum, map_smul] at a
  exact a

omit [KV.API] in
lemma record_pair (y : ChargeVec) : record (fun x => x.pair y) = y := by
  ext <;> simp [record, ChargeVec.time, ChargeVec.rot, ChargeVec.boost, ChargeVec.pair]

omit [KV.API] in
lemma norm_frame_dual (n : sph 2) :
    ‖(sph.round n)⁻¹ * (sph.frame n)ᵀ‖ ≤ 1 := by
  let d := sph.denom (sph.side n) (sph.incl n)
  have hd : 1 ≤ d := sph.denom_side n
  have e : ‖(sph.frame n)ᵀ‖ ≤ d := by
    refine (Matrix.norm_le_iff (by linarith)).mpr fun i j => ?_
    have s : sph.frame n j i ^ 2 ≤ d ^ 2 :=
      calc
        _ ≤ ∑ k, sph.frame n k i ^ 2 := Finset.single_le_sum
          (f := fun k => sph.frame n k i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ = sph.round n i i := by simp only [sq]; rfl
        _ = _ := by simp [sph.round_eq, d]
    exact le_of_sq_le_sq (by rwa [Matrix.transpose_apply, Real.norm_eq_abs, sq_abs]) (by linarith)
  rw [sph.round_eq, Coord.inv_smul, inv_one, Matrix.smul_mul, Matrix.one_mul,
    norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hs : 0 < d ^ 2 := pow_pos (by linarith) _
  exact (inv_mul_le_iff₀ hs).mpr (e.trans (by nlinarith))

omit [KV.API] in
lemma norm_ckv (hx : ‖x‖ ≤ 1) (t : ℝ) (n : sph 2) : ‖ckv x (t, n)‖ ≤ 12 := by
  simp only [Prod.norm_def, max_le_iff] at hx
  obtain ⟨ha, hb, hu, hv⟩ := hx
  have e {r s : ℝ} (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
      ‖r • x.2.2.1 + s • x.2.2.2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hu) ((mul_le_of_le_one_left (norm_nonneg _) hs).trans hv)).trans
      (by norm_num)
  have h1 : ‖x.coeff t‖ ≤ 2 := e (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
  have h2 : ‖x.coeff' t‖ ≤ 2 := e (by rw [norm_neg]; exact Real.abs_sin_le_one _)
    (Real.abs_cos_le_one _)
  have hn := sph.norm_le_one n
  have prod (i j) : ‖x.2.1 i * n.1 j‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm _ _).trans hb)).trans
      ((norm_le_pi_norm _ _).trans hn)
  have h3 : ‖crossProduct x.2.1 n.1‖ ≤ 2 := by
    have sub (i j) : ‖x.2.1 i * n.1 j - x.2.1 j * n.1 i‖ ≤ 2 :=
      (norm_sub_le ..).trans ((add_le_add (prod _ _) (prod _ _)).trans (by norm_num))
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · exact sub 1 2
    · exact sub 2 0
    · exact sub 0 1
  simp only [ckv, norm_tx, max_le_iff]
  constructor
  · refine (norm_add_le ..).trans ((add_le_add ha (norm_dotProduct_le ..)).trans ?_)
    calc
      _ ≤ 1 + (3 : ℕ) * (2 : ℝ) * 1 := by gcongr
      _ ≤ _ := by norm_num
  · refine (norm_mulVec_le ..).trans ?_
    have hf := norm_frame_dual n
    have hv := (norm_add_le ..).trans (add_le_add h3 h1)
    calc
      _ ≤ (3 : ℕ) * (1 : ℝ) * (2+2) := by gcongr
      _ ≤ _ := by norm_num

lemma lip : ∃ C : ℝ, 0 < C ∧ ∀ {t τ σ}, OnCut τ t → OnCut σ t →
    ∀ E, (∀ n, ‖τ (t,n) - σ (t,n)‖ ≤ E) → ‖charges τ t - charges σ t‖ ≤ C * E := by
  let C := 36 * area2.real univ + 1
  have pos : 0 < C := by unfold C; positivity
  refine ⟨C, pos, ?_⟩
  intro t τ σ ht hs E h
  have he : 0 ≤ E := (norm_nonneg _).trans (h (Classical.arbitrary _))
  have b (x : ChargeVec) (hx : ‖x‖ ≤ 1) : ‖charge τ t (ckv x) - charge σ t (ckv x)‖ ≤ C * E := by
    change ‖(∫ n, read τ x (t,n) ∂area2) - (∫ n, read σ x (t,n) ∂area2)‖ ≤ _
    rw [← integral_sub (int_read ht _) (int_read hs _)]
    refine (norm_integral_le_of_norm_le_const (C := (3 : ℕ) * E * 12) (ae_of_all _ ?_)).trans ?_
    · intro n
      rw [read, read, bil, bil, single_one_dotProduct, single_one_dotProduct, ← Pi.sub_apply,
        ← Matrix.sub_mulVec]
      have k := norm_ckv hx t n
      exact (norm_le_pi_norm _ _).trans ((norm_mulVec_le ..).trans (by gcongr; exact h n))
    · unfold C; push_cast; linarith
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub,
    pi_norm_le_iff_of_nonneg (mul_nonneg pos.le he), Pi.sub_apply, charges]
  refine ⟨b _ ?_, fun i => b _ ?_, fun i => b _ ?_, fun i => b _ ?_⟩ <;>
    simp [ChargeVec.time, ChargeVec.rot, ChargeVec.boost, Prod.norm_def, Pi.norm_single]

/-! ## Change of marking -/

section
omit [KV.API]
variable {B : cyl → cyl} {z : cyl → ℝ}

lemma flux_map (hb : IsWarp B z) {τ' y q}
    (ht : z q • cyl.pullback cyl B τ' q = τ q)
    (hy : jac cyl cyl B q *ᵥ ckv x q = ckv y (B q)) (hf : Cd cyl line 1 f) :
    flux τ x (f ∘ B) q = z q ^ 3 • flux τ' y f (B q) := by
  have g : cylMetric q = (z q ^ 2)⁻¹ • cyl.pullback cyl B cylMetric q := by
    rw [hb.conformal, inv_smul_smul₀ (pow_ne_zero 2 (hb.pos q).ne')]
  have i := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hb.det q))
  rw [flux, flux, g, ← ht, Coord.inv_smul, inv_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_succ, Mfd.pullback, Mfd.pullback, raise_pull _ _ _ i,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, ← Matrix.mulVec_mulVec, hy,
    jac_comp q (hf _) (hb.cd_one _)]
  simp only [Matrix.mulVec_mulVec]
  rw [Matrix.mul_assoc, ← mul_assoc (jac cyl cyl _ _), i, one_mul]

lemma change (hb : IsWarp B z) (hz : Continuous z) (f : cyl → ℝ) :
    ∫ q, f q ∂vol = ∫ q, z q ^ 3 • f (B q) ∂vol := by
  have d (q) : density (cylMetric (B q)) * |(jac cyl cyl B q).det| =
      density (cylMetric q) * z q ^ 3 := by
    have e := hb.conformal q
    rw [Mfd.pullback] at e
    rw [← density_pull, e, density, Matrix.det_smul, Fintype.card_fin, pow_right_comm,
      abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg (hb.pos q).le _), mul_comm, density]
  have c := (volume_cyl.change volume_cyl MeasurableSet.univ
    (fun q _ => ((hb.cd_one q).hasJacAt le_rfl).hasJacWithinAt)
    hb.bij.1.injOn (hz.pow 3).continuousOn (fun q _ => d q)).integral f
  rwa [image_univ, hb.bij.2.range_eq, Measure.restrict_univ] at c

end

section
variable [Wall.FGAPI] {M : Mfd 4} {W : Wall M} {U : Set M}

omit [KV.API] in
lemma onCut (h : W.Good ∞ U) (ht : ∀ n, (t,n) ∈ W.dom U) : OnCut (W.stress U) t :=
  fun n => (h.isStress (by decide) (by decide)).tensorAt _ (ht n)

open KV.API

/-- Compute a post-boost charge by recovering it and pulling back the step. -/
lemma boost_eq [CurvatureAPI]
    (h : W.Good ∞ U) (ht : ∀ q : cyl, |q.1 - t| ≤ 2 → q ∈ W.dom U)
    (v : ChargeVec) (hv : ∀ q, |(KV.flow v q).1 - q.1| ≤ 1) :
    charges ((W.remark (KV.flow v)).stress U) t = KV.act v (charges (W.stress U) t) := by
  let B := KV.flow v
  let τ' := (W.remark B).stress U
  have hb := warp v
  have hs : band (t-2) (t+2) ⊆ W.dom U :=
    fun q hq => ht q (abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have hs' : band (t-1) (t+1) ⊆ (W.remark B).dom U := by
    rw [W.remark_dom]
    rintro q ⟨h1, h2⟩
    obtain ⟨p, rfl⟩ := hb.bij.2 q
    have a := abs_le.mp (hv p)
    exact ⟨p, hs ⟨by linarith, by linarith⟩, rfl⟩
  have i : t ∈ Ioo (t-2) (t+2) := ⟨by linarith, by linarith⟩
  have i' : t ∈ Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  obtain ⟨f, hf⟩ := step_exists i'
  have hg : Step (t-2) (t+2) (f ∘ B) :=
    ⟨hf.cd.comp hb.cd_one,
     fun q h => hf.left _ (by linarith [(abs_le.mp (hv q)).2]),
     fun q h => hf.right _ (by linarith [(abs_le.mp (hv q)).1])⟩
  have ct := onCut h (t := t) (fun _ => hs (Ioo_subset_Icc_self i))
  have cz0 := cd_weight.continuous.comp ((continuous_const (y := v)).prodMk continuous_id)
  have cz : Continuous (KV.weight v) := cz0
  change record (fun y => charge τ' t (ckv y)) = _
  refine (congrArg record ?_).trans (record_pair _)
  funext y
  rw [pair_act, ← pairing ct]
  let x := KV.drag (-v) y
  have hy (q) : jac cyl cyl B q *ᵥ ckv x q = ckv y (B q) := by
    have eq : KV.drag v x = y := by simpa [drag_zero] using (drag_add v y 1 (-1)).symm
    rw [flow_ckv, eq]
  have h' := h.remark hb
  rw [← recover (h.isStress (by decide) (by decide)) le_rfl hs hg i,
    ← recover (h'.isStress (by decide) (by decide)) le_rfl hs' hf i',
    change hb cz]
  exact integral_congr_ae (ae_of_all _ fun q =>
    (flux_map hb (h.stress_remark hb q) (hy q) hf.cd).symm)

def turned (t : ℝ) (y : ChargeVec) : ChargeVec :=
  (y.1, -y.2.1,
    -Real.cos t • y.2.2.1 + -Real.sin t • y.2.2.2,
    -Real.sin t • y.2.2.1 + Real.cos t • y.2.2.2)

def flipQ (t : ℝ) (Q : ChargeVec) := record (fun y => (turned t y).pair Q)

omit [Wall.FGAPI] [KV.API] in
lemma flip_time (t Q) : (flipQ t Q).1 = Q.1 := by
  simp [flipQ, record, ChargeVec.time, turned, ChargeVec.pair]

omit [Wall.FGAPI] [KV.API] in
lemma turned_field (t y n) :
    ckv (turned t y) (t,n) = -(jac cyl cyl cylRev (-t,n) *ᵥ ckv y (0,n)) := by
  have trig (u : V 3) : (Real.sin t ^ 2 + Real.cos t ^ 2) • u = u := by
    rw [Real.sin_sq_add_cos_sq, one_smul]
  have a : (turned t y).coeff t = -y.2.2.1 := by
    refine Eq.trans ?_ (congrArg Neg.neg (trig _))
    dsimp [ChargeVec.coeff, turned]
    module
  have b : (turned t y).coeff' t = y.2.2.2 := by
    refine Eq.trans ?_ (trig _)
    dsimp [ChargeVec.coeff', turned]
    module
  simp only [ckv, a, b, jac_cylRev]
  simp [turned, ChargeVec.coeff, ChargeVec.coeff', ← tx_neg, ← neg_add, -neg_add_rev,
    Matrix.mulVec_neg, -cross_anticomm]

lemma charges_flip (h : W.Good ∞ U) (ht : ∀ n, (t,n) ∈ W.dom U) :
    charges ((W.reverse.remark (cylShift t)).stress U) 0 = flipQ t (charges (W.stress U) t) := by
  let σ := (W.reverse.remark (cylShift t)).stress U
  change record (fun y => charge σ 0 (ckv y)) = _
  refine congrArg record (funext fun y => ?_)
  rw [← pairing (onCut h ht), charge, charge]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  have a := h.reverse.stress_remark (isWarp_cylShift t) (-t,n)
  rw [one_smul, Mfd.pullback, jac_cylShift, pull_one, h.stress_reverse, Mfd.pullback] at a
  simp only [cylShift, neg_add_cancel, cylRev, neg_neg] at a
  dsimp only [σ]
  rw [a, turned_field, bil_pull, jac_cylRev_axis, bil_neg_left, bil_neg_right]

end

/-! ## Motion and linearization -/

open KV.API

def launch : Knob →L[ℝ] ChargeVec :=
  .prod 0 (.prod 0 (.id _ _))

def motion : Motion where
  act w := (IsLinearMap.mk' _ (linear_act (launch w))).toContinuousLinearMap
  boost w := KV.flow (launch w)
  flip := flipQ

lemma act_cd : ContDiff ℝ 2 motion.act := by
  have c := (contDiff_act.fderiv (g := fun _ => 0) (n := 2) contDiff_const
    (by decide)).comp launch.contDiff
  convert c using 1
  funext w
  exact (motion.act w).fderiv.symm

lemma motion_lin (w Q) : motion.lin w Q = KV.bracket (KV.theta (launch w)) Q := by
  have a : HasDerivAt (fun s : ℝ => motion.act (s • w)) (motion.lin w) 0 := by
    have p := (hasDerivAt_id' (0 : ℝ)).smul_const w
    have c := (act_cd.differentiable (by decide) ((0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 p rfl
    simp only [one_smul, zero_smul] at c
    exact c
  have b := a.clm_apply (hasDerivAt_const _ Q)
  rw [map_zero, add_zero] at b
  apply b.unique
  exact (hasDerivAt_act (launch w) Q).congr_of_eventuallyEq (Eventually.of_forall fun s => by
    change KV.act (launch (s • w)) Q = _
    rw [map_smul])

lemma boost_cd : Cd ((flat 3 ×ᵐ flat 3) ×ᵐ cyl) cyl ∞ (Function.uncurry motion.boost) := by
  have h := (cd_iff_contDiff (flat 3 ×ᵐ flat 3) KV.alg).mpr (launch.contDiff (n := ∞))
  have k := h.comp (cd_fst (N := cyl) (reg_flat.prod reg_flat))
  exact cd_flow.comp (k.prodMk (cd_snd reg_cyl))

lemma boost_zero (q) : motion.boost 0 q = q := by
  change KV.flow (launch 0) q = _
  rw [map_zero, KV.API.flow_zero]

lemma boost_small : ∃ R : ℝ, 0 < R ∧ ∀ w, ‖w‖ < R →
    ∀ q, |(motion.boost w q).1 - q.1| ≤ 1 := by
  let p := 2 * Real.pi
  let d := fun z : Knob × cyl => |(motion.boost z.1 z.2).1 - z.2.1|
  have c : Continuous d := (boost_cd.continuous.fst.sub continuous_snd.fst).abs
  obtain ⟨u, v, hu, _, su, sv, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 0)) (compact_band (a := 0) (b := p)) (isOpen_Iio.preimage c)
    (show {0} ×ˢ band 0 p ⊆ d ⁻¹' Iio 1 from by
      rintro ⟨_, q⟩ ⟨rfl, _⟩; simp [d, boost_zero])
  obtain ⟨R, pos, hR⟩ := Metric.isOpen_iff.mp hu _ (su rfl)
  refine ⟨R, pos, ?_⟩
  rintro w hw ⟨t,n⟩
  have per : Function.Periodic (fun r : ℝ => d (w,(r,n))) p := by
    intro r
    change |(KV.flow (launch w) (cylShift p (r,n))).1 - (r+p)| = _
    rw [flow_period, cylShift, add_sub_add_right_eq_sub]
    rfl
  obtain ⟨r, hr, he⟩ := per.exists_mem_Ico Real.two_pi_pos t 0
  rw [zero_add] at hr
  change d (w,(t,n)) ≤ 1
  rw [he]
  exact le_of_lt (h ⟨hR (mem_ball_zero_iff.mpr hw), sv (Ico_subset_Icc_self hr)⟩)

public theorem makeAPI [CurvatureAPI] [Wall.FGAPI] : API where
  ckv := pairing
  lip := lip
  conserve := fun h hk _ _ hi => conserve h hk hi
  motion := by
    obtain ⟨R, pos, hv⟩ := boost_small
    refine ⟨motion, R, {
      pos := pos
      act_cd := act_cd.contDiffAt
      act_zero := ?_
      core := ?_
      response := ?_
      boost_cd := boost_cd.cdOn
      boost_zero := funext boost_zero
      warp := fun _ _ => ⟨_, warp _⟩
      cancel := ?_
      periodic := fun w _ => flow_period (launch w)
      charges_boost := fun h _ ht w hw => boost_eq h ht (launch w) (hv w hw)
      charges_flip := fun h _ ht => charges_flip h ht
      flip_time := flip_time
    }⟩
    · intro x
      change KV.act (launch 0) x = x
      rw [map_zero, act_zero]
    · rintro w ⟨a,b,r⟩ hr
      change r = 0 at hr
      rw [hr, motion_lin]
      simp [KV.bracket, KV.theta, launch, ChargeVec.core]
    · rintro w ⟨a,b,u,v⟩
      refine ⟨-1, 1, by simp, by simp, ?_⟩
      rw [motion_lin]
      simp [KV.bracket, KV.theta, launch, ChargeVec.tail, add_comm, -cross_anticomm]
    · intro w _ q
      change KV.flow (launch w) (KV.flow (launch (-w)) q) = q
      rw [map_neg]
      simpa only [neg_neg] using flow_neg_flow (-(launch w)) q

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Charge.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Charge
