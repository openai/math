module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Testing in coordinates

* Symbol calculations, parallel covector obstruction from NoK.
* A regular-point chart supplies some test; final removability criterion.
* Derivative identities for an individual element in the archive contradiction.
* Limit rigidity, via untwisting to a parallel covector.
* Interior estimate and compactness argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

-- Favor the instance path through the normed structure, as works well
-- for calculus lemmas here; also cache this structure on key spaces.

attribute [local instance 1002] NormedSpace.toModule AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace PseudoMetricSpace.toUniformSpace
  UniformSpace.toTopologicalSpace

lemma radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius; positivity

abbrev E := V 4
@[reducible] local instance (priority := 1002) : NormedAddCommGroup E := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ E := by infer_instance

abbrev Cov := E →L[ℝ] ℝ
abbrev Lin := E →L[ℝ] E

@[reducible] local instance (priority := 1002) : NormedAddCommGroup Lin := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ Lin := by infer_instance

abbrev Bil := E →L[ℝ] Lin

@[reducible] local instance (priority := 1002) : NormedAddCommGroup Cov := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ Cov := by infer_instance
@[reducible] local instance (priority := 1002) : NormedAddCommGroup Bil := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ Bil := by infer_instance
@[reducible] local instance (priority := 1002) : NormedAddCommGroup (Mat 4 4) := by infer_instance
@[reducible] local instance (priority := 1002) : NormedSpace ℝ (Mat 4 4) := by infer_instance

abbrev pr (i : Fin 4) : Cov := ContinuousLinearMap.proj i

section

def build (T : T3 4) : Bil :=
  ∑ j, ∑ k, (pr j).smulRight ((pr k).smulRight (fun i => T i j k : E))

def gam (g : E → Mat 4 4) (x : E) : Bil := build (Coord.christ g x)

lemma gam_apply (g : E → Mat 4 4) (x v w : E) :
    gam g x v w = Coord.christApply g x v w := by
  ext i
  simp [gam, build, Coord.christApply, pr, mul_comm, mul_left_comm]

lemma build_cd (k : ℕ∞ω) : ContDiff ℝ k build := by
  let S := ContinuousLinearMap.smulRightL ℝ E
  refine ContDiff.sum fun j _ => ContDiff.sum fun m _ =>
    ((S Lin (pr j)).contDiff.comp ((S E (pr m)).contDiff.comp ?_))
  exact contDiff_pi.mpr fun i => contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_id i) j) m

lemma gam_tends {ι : Type} {l : Filter ι} {G : ι → E → Mat 4 4} {g : E → Mat 4 4} {x : E}
    {k : ℕ∞ω} (h : TendsCAt (k + 1) l G g x) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => gam (G i)) (gam g) x :=
  (h.christ le_rfl hd).post (build_cd k).contDiffAt

lemma gam_cd {g : E → Mat 4 4} {x : E} (h : Coord.IsMetricAt 2 g x) :
    ContDiffAt ℝ 1 (gam g) x :=
  (gam_tends (l := (⊤ : Filter Unit)) (k := 1) h.contDiffAt.tendsCAt h.det_ne).contDiffAt

/-! ## Removability implies failure of an exclusion -/

lemma aperture {h : E → Mat 4 4} (hc : ContinuousAt h 0) (hl : Lorentz (h 0)) :
    ∃ (q : Cov) (K : ℝ), ∀ᶠ x in 𝓝 0, ∀ v : E,
      ‖v‖ ^ 2 ≤ K * (q v ^ 2 + |bil (h x) v v|) := by
  obtain ⟨u, hu⟩ := hl.exists_neg
  let q : Cov := {
    toFun := bil (h 0) u
    map_add' := fun _ _ => bil_add_right ..
    map_smul' := fun _ _ => bil_smul_right ..
    cont := continuous_const.bil continuous_const continuous_id }
  have hn : ∀ᶠ z : E × ℝ in 𝓝 (0, 0), ∀ v ∈ Metric.sphere (0 : E) 1,
      z.2 < q v ^ 2 + |bil (h z.1) v v| := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have ht : 0 < q v ^ 2 + |bil (h 0) v v| := by
      by_cases he : q v = 0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (abs_pos.mpr (hl.perp_pos hu he hv0).ne')
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (abs_nonneg _)
    have h1 : ContinuousAt (fun z : (E × ℝ) × E => h z.1.1) ((0,0),v) :=
      ContinuousAt.comp (by exact hc) continuousAt_fst.fst
    exact continuousAt_fst.snd.eventually_lt
      (((q.continuous.continuousAt.comp continuousAt_snd).pow 2).add
        ((h1.bil continuousAt_snd continuousAt_snd).abs)) ht
  rw [nhds_prod_eq] at hn
  obtain ⟨s, hs, t, ht, hn⟩ := mem_prod_iff.mp hn
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ t, 0 < a :=
    (show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ t ∧ 0 < a from inter_mem (nhdsWithin_le_nhds ht)
      self_mem_nhdsWithin).exists
  refine ⟨q, a⁻¹, mem_of_superset hs fun x hx v => ?_⟩
  rw [le_inv_mul_iff₀ ha0]
  by_cases hv : v = 0
  · simp [hv]
  let b := ‖v‖
  let w := b⁻¹ • v
  have hb : 0 < b := norm_pos_iff.mpr hv
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show w = b⁻¹ • v from rfl, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_cancel₀ hb.ne']
  calc
    _ ≤ (q w ^ 2 + |bil (h x) w w|) * b ^ 2 :=
      mul_le_mul_of_nonneg_right (hn (a := (x, a)) ⟨hx, ha⟩ w hw).le (sq_nonneg _)
    _ = q (b • w) ^ 2 + |bil (h x) (b • w) (b • w)| := by
      conv_rhs => rw [map_smul, bil_smul_smul, abs_mul, abs_sq, smul_eq_mul]
      ring
    _ = _ := by rw [show b • w = v from smul_inv_smul₀ hb.ne' v]

lemma on_radius {P : E → Prop} (h : ∀ᶠ y in 𝓝 0, P y) :
    ∀ᶠ k : ℕ in atTop, ∀ y, ‖y‖ < 2 * radius k → P y := by
  have hr : Tendsto radius atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop (Tendsto.const_mul_atTop (by norm_num) ?_) _
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  obtain ⟨r, hr0, h⟩ := Metric.eventually_nhds_iff_ball.mp h
  filter_upwards [(hr.const_mul 2).eventually_lt_const (by simpa using hr0)] with k hk y hy
  exact h y (by simpa only [Metric.mem_ball, dist_zero_right] using hy.trans hk)

lemma test_exists {h : E → Mat 4 4} (hc : ContDiffAt ℝ 2 h 0)
    (hl : ∀ᶠ y in 𝓝 0, Lorentz (h y)) : ∃ k C q, Test k h C q := by
  have hm : ∀ᶠ y in 𝓝 0, Coord.IsMetricAt 2 h y := by
    filter_upwards [hl, eventually_eventually_nhds.mpr hl, hc.eventually (by decide)] with
      y h1 h2 h3
    exact ⟨h3, h2.mono fun _ e => e.isSymm, h1.det_ne⟩
  obtain ⟨q, K, hq⟩ := aperture hc.continuousAt hl.self_of_nhds
  have hcg := gam_cd hm.self_of_nhds
  obtain ⟨L, t, ht, hL⟩ := hcg.exists_lipschitzOnWith
  let M := ‖gam h 0‖ + 1
  have hM : ∀ᶠ y in 𝓝 0, ‖gam h y‖ < M :=
    (ContinuousAt.norm (f := gam h) hcg.continuousAt).eventually_lt_const (lt_add_one _)
  have bound (c : ℝ) : ∀ᶠ k : ℕ in atTop, c ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)
  have hex : ∀ᶠ k in atTop, Test k h (gam h) q := by
    filter_upwards [on_radius hm, on_radius hq, on_radius hM, on_radius (eventually_mem_set.mpr ht),
      bound K, bound L, bound M, bound ‖q‖] with k hm' hq' hM' ht' hk hl' hb hqb
    exact {
      metric := hm'
      symbol := fun y _ => gam_apply h y
      small := fun y hy => (hM' y hy).le.trans hb
      diff := fun y hy => (gam_cd (hm' y hy)).differentiableAt one_ne_zero
      lip := fun y z hy hz =>
        (hL.norm_sub_le (ht' y hy) (ht' z hz)).trans
          (mul_le_mul_of_nonneg_right hl' (norm_nonneg _))
      bound_q := hqb
      width := fun y hy v =>
        (hq' y hy v).trans (mul_le_mul_of_nonneg_right hk (by positivity)) }
  obtain ⟨k, hk⟩ := hex.exists
  exact ⟨k, _, _, hk⟩

lemma not_removable {g : E → Mat 4 4}
    (blind : ∀ n : ℕ, ∀ U ∈ 𝓝[≠] (0 : E), Blind n g U) : ¬ Removable g := by
  rintro ⟨F, p, h, hc, hl, hF, hg⟩
  let h' (y : E) := h (y + p)
  let F' (x : E) := F x - p
  obtain ⟨k, C, q, he⟩ : ∃ k C q, Test k h' C q := by
    apply test_exists
    · exact (show ContDiffAt ℝ 2 h (0 + p) from by simpa using hc).comp 0
        (contDiffAt_id.add contDiffAt_const)
    · have ht : Tendsto (fun y => y + p) (𝓝 0) (𝓝 p) := by
        simpa using (tendsto_id (α := E) (x := 𝓝 0)).add_const p
      exact ht.eventually hl
  let U := {x | ‖F' x‖ ≤ radius k ∧ ContDiffAt ℝ 2 F' x ∧ g x = Coord.pullback F' h' x}
  have hm : U ∈ 𝓝[≠] (0 : E) := by
    have hb := (hF.sub_const p).norm.eventually_lt_const
      (show ‖p - p‖ < radius k by simpa using radius_pos k)
    filter_upwards [hg, hb] with x hx hx'
    refine ⟨hx'.le, hx.1.sub contDiffAt_const, hx.2.trans ?_⟩
    have hj : jacmat F' x = jacmat F x := by
      ext i j
      simp only [jacmat_apply, pd, F', fderiv_sub_const]
    rw [Coord.pullback, Coord.pullback, hj]
    simp [F', h']
  exact blind k U hm k le_rfl ⟨_, _, _, _, he, fun _ hx => hx⟩

/-! ## Parallel covectors -/

structure Patch (g : E → Mat 4 4) (U : Set E) : Prop where
  open_ : IsOpen U
  convex : Convex ℝ U
  nonempty : U.Nonempty
  metric (x) : x ∈ U → Coord.IsMetricAt 2 g x
  no_killing : Coord.NoKilling g U

variable {g : E → Mat 4 4} {U : Set E}

lemma covector_apply (α : Cov) (v : E) :
    α v = ∑ i, v i * α (Pi.single i 1) := by
  have hv : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    ext i
    simp [Pi.single_apply]
  conv_lhs =>
    rw [← hv, map_sum]
    arg 2; ext i
    rw [map_smul, smul_eq_mul]

lemma parallel_cd (p : Patch g U) {α : E → Cov}
    (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (he : ∀ x ∈ U, ∀ u v : E, fderiv ℝ α x u v = α x (gam g x u v)) :
    ∀ x ∈ U, ContDiffAt ℝ 2 α x := by
  let L := ContinuousLinearMap.compL ℝ E E ℝ
  let A (x : E) := (L (α x)).comp (gam g x)
  have hd (x) (hx : x ∈ U) : HasFDerivAt α (A x) x :=
    (ha x hx).hasFDerivAt.congr_fderiv (by
      ext u v
      exact he x hx u v)
  have hA : ContinuousOn A U := fun x hx =>
    ((L.continuous.continuousAt.comp (ha x hx).continuousAt).clm_comp
      (gam_cd (p.metric x hx)).continuousAt).continuousWithinAt
  intro x hx
  have h1 : ContDiffAt ℝ 1 α x :=
    contDiffAt_one_iff.mpr ⟨A, U, p.open_.mem_nhds hx, hA, hd⟩
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨A, ⟨U, p.open_.mem_nhds hx, hd⟩,
      (L.contDiff.contDiffAt.comp x h1).clm_comp (gam_cd (p.metric x hx))⟩

lemma Patch.parallel [CurvatureAPI] (p : Patch g U) {α : E → Cov}
    (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (he : ∀ x ∈ U, ∀ u v : E, fderiv ℝ α x u v = α x (gam g x u v)) :
    ∀ x ∈ U, α x = 0 := by
  let e (i : Fin 4) : E := Pi.single i 1
  let L : Cov →L[ℝ] E := ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (e i)
  let X := L ∘ α
  have hz : EqOn X 0 U := by
    refine Coord.noKilling_iff.mp p.no_killing X (fun x hx =>
      L.contDiff.contDiffAt.comp x (parallel_cd p ha he x hx)) ?_
    intro x hx
    have hs := ((p.metric x hx).of_le (show 1 ≤ (2 : ℕ∞ω) from by decide)).christ_symm
    have pd' (i j) : pd i X x j = ∑ k, Coord.christ g x k i j * X x k := by
      rw [pd, (L.hasFDerivAt.comp x (ha x hx).hasFDerivAt).fderiv]
      change fderiv ℝ α x (e i) (e j) = _
      rw [he x hx, gam_apply, covector_apply]
      have hc (k) : Coord.christApply g x (e i) (e j) k = Coord.christ g x k i j := by
        simp [Coord.christApply, e, Pi.single_apply]
      simp_rw [hc]
      rfl
    ext i j
    simp only [Coord.symgrad, Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply, pd', hs]
    ring
  intro x hx
  have hs (i) : α x (Pi.single i 1) = 0 := congrFun (hz hx) i
  ext v
  rw [covector_apply]
  simp [hs]

/-! ## Rescaled equations -/

/-- A realization after scaling back to the fixed ball. -/
structure Field (k : ℕ) (U : Set E) (c : ℝ) (g h : E → Mat 4 4)
    (C : E → Bil) (q : Cov) (F : E → E) : Prop where
  test : Test k h C q
  small (x : E) : x ∈ U → ‖F x‖ ≤ radius k
  smooth (x : E) : x ∈ U → ContDiffAt ℝ 2 F x
  eq : EqOn (Coord.pullback F h) ((c ^ 2) • g) U

variable {k : ℕ} {c : ℝ} {h : E → Mat 4 4} {C : E → Bil} {q : Cov} {F : E → E}

lemma field_zoom (G : E → Mat 4 4) (test : Test k h C q)
    (hf : ∀ y ∈ (fun x => c • x) '' U,
      ‖F y‖ ≤ radius k ∧ ContDiffAt ℝ 2 F y ∧ G y = Coord.pullback F h y) :
    Field k U c (fun x => G (c • x)) h C q (fun x => F (c • x)) := by
  let L : Lin := c • ContinuousLinearMap.id ℝ E
  have hh x (hx : x ∈ U) := hf (L x) ⟨x, hx, rfl⟩
  refine ⟨test, fun x hx => (hh x hx).1, fun x hx =>
    (hh x hx).2.1.comp x L.contDiff.contDiffAt, fun x hx => ?_⟩
  have hd := (hh x hx).2.1.differentiableAt (by decide)
  have hj : jacmat (F ∘ L) x = c • jacmat F (L x) := by
    ext i j
    rw [Matrix.smul_apply, jacmat_apply, jacmat_apply, pd, pd,
      (hd.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    change fderiv ℝ F (L x) (c • Pi.single j 1) i = _
    rw [map_smul, Pi.smul_apply]
  change Coord.pullback (F ∘ L) h x = c ^ 2 • G (L x)
  rw [(hh x hx).2.2, Coord.pullback, hj, pull_smul]
  rfl

namespace Field

variable (W : Field k U c g h C q F) {x : E}
include W

lemma inside (hx : x ∈ U) : ‖F x‖ < 2 * radius k :=
  (W.small x hx).trans_lt (by linarith only [radius_pos k])

lemma aperture (hx : x ∈ U) (u : E) :
    ‖fderiv ℝ F x u‖ ^ 2 ≤
      k * (q (fderiv ℝ F x u) ^ 2 + |c ^ 2 * bil (g x) u u|) := by
  have he : bil (h (F x)) (fderiv ℝ F x u) (fderiv ℝ F x u) = c ^ 2 * bil (g x) u u := by
    rw [← jacmat_mulVec, ← bil_pull]
    change bil (Coord.pullback F h x) _ _ = _
    rw [W.eq hx, Pi.smul_apply, smul_bil]
  rw [← he]
  exact W.test.width _ (W.inside hx) _

lemma det (hc : c ≠ 0) (hx : x ∈ U) (hg : (g x).det ≠ 0) : (jacmat F x).det ≠ 0 := by
  have hh : (Coord.pullback F h x).det ≠ 0 := by
    rw [W.eq hx, Pi.smul_apply, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hg
  exact (pull_det_ne_iff.mp hh).2

lemma derivative_pos (hc : c ≠ 0) (hx : x ∈ U) (hg : (g x).det ≠ 0) :
    0 < ‖fderiv ℝ F x‖ := by
  refine norm_pos_iff.mpr fun he => W.det hc hx hg ?_
  have hj : jacmat F x = 0 := by
    ext i j
    rw [jacmat_apply, pd, he]
    rfl
  rw [hj, Matrix.det_zero]

lemma hessian (hx : x ∈ U) (u v : E) :
    fderiv ℝ (fderiv ℝ F) x u v = (fderiv ℝ (jacmat F) x u) *ᵥ v := by
  have hd := ((W.smooth x hx).jacmat (r := 1) (by decide)).differentiableAt one_ne_zero
  have he : fderiv ℝ F = matCL 4 4 ∘ jacmat F := funext fun _ => (matCL_jacmat ..).symm
  rw [he, ((matCL 4 4).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

lemma rule [CurvatureAPI] (ho : IsOpen U) (hc : c ≠ 0)
    (hx : x ∈ U) (hg : (g x).det ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ F) x u v =
      fderiv ℝ F x (gam g x u v) - C (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  have he := Coord.christApply_congr (W.eq.eventuallyEq_of_mem (ho.mem_nhds hx))
  rw [Coord.christApply_smul (pow_ne_zero _ hc)] at he
  have hi := W.inside hx
  have hm := (W.test.metric _ hi).of_le (show 1 ≤ (2 : ℕ∞ω) from by decide)
  have hh := hm.christApply_pullback (W.smooth x hx) (W.det hc hx hg) u v
  rw [he, jacmat_mulVec, jacmat_mulVec, jacmat_mulVec] at hh
  rw [W.hessian hx, W.test.symbol _ hi, gam_apply, hh, add_sub_cancel_left]

end Field

/-! ## Some limit lemmas -/

variable {ι : Type} {l : Filter ι}

lemma bounded_ultralimit {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    {l : Ultrafilter ι} {f : ι → X} {K : ℝ} (h : ∀ᶠ i in (l : Filter ι), ‖f i‖ ≤ K) :
    Tendsto f l (𝓝 (limUnder (l : Filter ι) f)) := by
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : X) K).ultrafilter_le_nhds
    (l.map f) (le_principal_iff.mpr (h.mono fun _ hi =>
      Metric.mem_closedBall.mpr (by simpa using hi)))
  have ht : Tendsto f l (𝓝 x) := hx
  rwa [ht.limUnder_eq]

def Joint {X : Type} [TopologicalSpace X]
    (l : Filter ι) (U : Set E) (f : ι → E → X) (f₀ : E → X) : Prop :=
  ∀ x ∈ U, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x))

lemma Joint.point {X : Type} [TopologicalSpace X]
    {f : ι → E → X} {f₀ : E → X} (h : Joint l U f f₀) (x) (hx : x ∈ U) :
    Tendsto (fun i => f i x) l (𝓝 (f₀ x)) :=
  (h x hx).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma Joint.der {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [l.NeBot]
    {A : ι → E → E →L[ℝ] X} {A₀ : E → E →L[ℝ] X}
    (h : Joint l U A A₀) (ho : IsOpen U)
    {f : ι → E → X} {f₀ : E → X}
    (hf : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (f₀ x)))
    (hd : ∀ x ∈ U, ∀ᶠ z in l ×ˢ 𝓝 x, HasFDerivAt (f z.1) (A z.1 z.2) z.2) :
    ∀ x ∈ U, HasFDerivAt f₀ (A₀ x) x :=
  fun x hx => hasFDerivAt_of_tendstoUniformlyOnFilter (g' := fun _ => A₀ x)
    ((tendstoUniformlyOnFilter_iff tendsto_const_nhds).mpr (h x hx)) (hd x hx)
    (mem_of_superset (ho.mem_nhds hx) fun y => hf y)

lemma small_near {X : Type} [NormedAddCommGroup X]
    {f : ι → X} {b : X} (h : Tendsto f l (𝓝 b)) :
    ∃ K : ℝ, ∀ᶠ i in l, ‖f i‖ ≤ K :=
  ⟨‖b‖ + 1, (h.norm.eventually_lt_const (lt_add_one _)).mono fun _ h' => h'.le⟩

lemma joint_bdd {X : Type} [NormedAddCommGroup X]
    {A : ι → E → X} {B : E → X} (h : Joint l U A B)
    {s : Set E} (hc : IsCompact s) (hs : s ⊆ U) :
    ∃ K, ∀ᶠ i in l, ∀ y ∈ s, ‖A i y‖ ≤ K := by
  have H y (hy : y ∈ s) := small_near (h y (hs hy))
  obtain ⟨K, hK⟩ := hc.exists_uniform_le (l := l) (f := fun z => ‖A z.1 z.2‖) H
  exact ⟨K, hK.all_of_nhdsSet⟩

def Exact (w : E → Cov) (U : Set E) : Prop :=
  ∃ φ, ∀ x ∈ U, HasFDerivAt φ (w x) x

lemma Joint.exact_limit {l : Ultrafilter ι} {A : ι → E → Cov} {A₀ : E → Cov}
    (h : Joint (l : Filter ι) U A A₀) (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (he : ∀ᶠ i in (l : Filter ι), Exact (A i) U) : Exact A₀ U := by
  obtain ⟨o, hon⟩ := hn

  let φ i := Classical.epsilon fun f => ∀ x ∈ U, HasFDerivAt f (A i x) x
  have hφ : ∀ᶠ i in (l : Filter ι), ∀ x ∈ U, HasFDerivAt (φ i) (A i x) x :=
    he.mono fun _ hi => Classical.epsilon_spec hi
  let f i x := φ i x - φ i o
  let g x := limUnder (l : Filter ι) (fun i => f i x)
  refine ⟨g, h.der ho (f := f) (fun x hx => ?_) (fun x hx => ?_)⟩
  · have hs := hc.segment_subset hon hx
    have hcomp : IsCompact (segment ℝ o x) := by
      rw [segment_eq_image']
      exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨K, hK⟩ := joint_bdd h hcomp hs
    apply bounded_ultralimit (K := K * ‖x - o‖)
    filter_upwards [hK, hφ] with i hi hi'
    exact (convex_segment ..).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy => (hi' y (hs hy)).hasFDerivWithinAt) hi
      (left_mem_segment ..) (right_mem_segment ..)
  · filter_upwards [tendsto_fst.eventually hφ, tendsto_snd.eventually
      (eventually_mem_set.mpr (ho.mem_nhds hx))] with z hi hy
    exact (hi _ hy).sub_const _

lemma weighted_exact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ho : IsOpen U) (hc : Convex ℝ U)
    {α : E → Cov} (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (hs : ∀ x ∈ U, ∀ u v : E, fderiv ℝ α x u v = fderiv ℝ α x v u)
    (f : E → X) (b : E → X)
    (hf : ∀ x ∈ U, HasFDerivAt f ((α x).smulRight (b x)) x)
    (H : X → ℝ) (hH : ∀ x ∈ U, DifferentiableAt ℝ H (f x)) :
    Exact (fun x => H (f x) • α x) U := by
  have hd (x) (hx : x ∈ U) :=
    ((hH x hx).hasFDerivAt.comp x (hf x hx)).smul (ha x hx).hasFDerivAt
  change Exact ((H ∘ f) • α) U
  refine hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho (fun x hx =>
    (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx u v => ?_)
  rw [(hd x hx).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  rw [hs x hx]
  ring

lemma untwist [CurvatureAPI] (p : Patch g U)
    {α : E → Cov} (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (β : E → Cov) (hb : Exact β U)
    (he : ∀ x ∈ U, ∀ u v : E,
      fderiv ℝ α x u v = α x (gam g x u v) - β x u * α x v) :
    ∀ x ∈ U, α x = 0 := by
  obtain ⟨φ, hφ⟩ := hb
  have hd (x) (hx : x ∈ U) := (hφ x hx).exp.smul (ha x hx).hasFDerivAt
  have hz : ∀ x ∈ U, ((fun y => Real.exp (φ y)) • α) x = 0 := by
    refine p.parallel (fun x hx => (hd x hx).differentiableAt) (fun x hx u v => ?_)
    rw [(hd x hx).fderiv]
    change _ = Real.exp (φ x) * α x _
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [he x hx]
    ring
  exact fun x hx => (smul_eq_zero.mp (hz x hx)).resolve_left (Real.exp_ne_zero _)

lemma has_eval {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : E → E →L[ℝ] X} {x} (h : DifferentiableAt ℝ B x) (v : E) :
    HasFDerivAt (fun y => B y v) ((ContinuousLinearMap.apply ℝ X v).comp (fderiv ℝ B x)) x :=
  (ContinuousLinearMap.apply ℝ X v).hasFDerivAt.comp x h.hasFDerivAt

/-! ## Limit rigidity -/

lemma factor {B : E → Lin} {α : E → Cov}
    (ho : IsOpen U)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ B x)
    (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (he : ∀ x ∈ U, ∀ v, α x v = 0 → B x v = 0)
    (hv : ∀ x ∈ U, ∃ v, α x v = 1) :
    ∃ L : E → E, (∀ x ∈ U, DifferentiableAt ℝ L x) ∧
      ∀ x ∈ U, ∀ v, B x v = α x v • L x := by
  let L x := B x (Classical.epsilon fun v => α x v = 1)
  have hL x (hx : x ∈ U) v : B x v = α x v • L x := by
    let w := Classical.epsilon fun v => α x v = 1
    have hw : α x w = 1 := Classical.epsilon_spec (hv x hx)
    have hz := he x hx (v - α x v • w) (by
      rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul] at hz
    exact sub_eq_zero.mp hz
  refine ⟨L, fun x hx => ?_, hL⟩
  obtain ⟨v, hv⟩ := hv x hx
  have h0 : α x v ≠ 0 := hv ▸ one_ne_zero
  have hv' := (has_eval (ha x hx) v).differentiableAt
  have ht : DifferentiableAt ℝ (fun y => (α y v)⁻¹ • B y v) x :=
    (hv'.inv h0).smul (has_eval (hd x hx) v).differentiableAt
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx, hv'.continuousAt.eventually_ne h0] with y hy h0'
  rw [hL y hy, inv_smul_smul₀ h0']

/-- Differentiate the factorization $B=L\alpha$.
Here $B$ takes value in the target, $\alpha$ is a 1-form. -/
lemma factor_derivative {B : E → Lin} {α : E → Cov} {L : E → E}
    {x : E} {G : Bil} {D : E} {d : ℝ}
    (hb : DifferentiableAt ℝ B x)
    (ha : DifferentiableAt ℝ α x)
    (hl : DifferentiableAt ℝ L x)
    (he : ∀ᶠ y in 𝓝 x, ∀ v, B y v = α y v • L y)
    (hv : ∃ v, α x v = 1)
    (db : ∀ u v : E, fderiv ℝ B x u v = B x (G u v) - (α x u * α x v) • D)
    (da : ∀ u v : E, fderiv ℝ α x u v = α x (G u v) - (d * α x u) * α x v) :
    HasFDerivAt L ((α x).smulRight (d • L x - D)) x := by
  refine hl.hasFDerivAt.congr_fderiv ?_
  obtain ⟨v, hv⟩ := hv
  apply ContinuousLinearMap.ext
  intro u
  have hh := DFunLike.congr_fun ((has_eval hb v).unique
    (((has_eval ha v).smul hl.hasFDerivAt).congr_of_eventuallyEq
      (he.mono fun _ hy => hy v))) u
  change fderiv ℝ B x u v = α x v • fderiv ℝ L x u + fderiv ℝ α x u v • L x at hh
  rw [db, da, he.self_of_nhds, hv, one_smul, mul_one, mul_one, sub_smul] at hh
  rw [eq_sub_of_add_eq hh.symm, ContinuousLinearMap.smulRight_apply]
  rw [sub_sub_sub_cancel_left, smul_sub, smul_smul, mul_comm _ d]

lemma eval_limit {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y]
    {A : ι → X →L[ℝ] Y} {A₀ : X →L[ℝ] Y}
    {x : ι → X} {x₀ : X}
    (ha : Tendsto A l (𝓝 A₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => A i (x i)) l (𝓝 (A₀ x₀)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hx)

/-- Exactness for the limit coefficient, though C₀ is not assumed differentiable. -/
lemma coefficient_exact {l : Ultrafilter ι}
    (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    {α : E → Cov} (ha : ∀ x ∈ U, DifferentiableAt ℝ α x)
    (hs : ∀ x ∈ U, ∀ u v : E, fderiv ℝ α x u v = fderiv ℝ α x v u)
    {F L : E → E} (b e : E → E)
    (df : ∀ x ∈ U, HasFDerivAt F ((α x).smulRight (b x)) x)
    (dl : ∀ x ∈ U, HasFDerivAt L ((α x).smulRight (e x)) x)
    {C : ι → E → Bil} {C₀ : E → Bil} {V : Set E} (m : MapsTo F U V)
    (cj : Joint (l : Filter ι) V C C₀)
    (cd : ∀ᶠ i in (l : Filter ι), ∀ y ∈ V, DifferentiableAt ℝ (C i) y)
    (a : ℝ) (q : Cov) :
    Exact (fun x => q (a • C₀ (F x) (L x) (L x)) • α x) U := by
  have hj : Joint (l : Filter ι) U
      (fun i x => q (a • C i (F x) (L x) (L x)) • α x)
      (fun x => q (a • C₀ (F x) (L x) (L x)) • α x) := by
    intro x hx
    let p := (l : Filter ι) ×ˢ 𝓝 x
    have cc : Tendsto (fun z => C z.1 (F z.2)) p (𝓝 (C₀ (F x))) :=
      (cj _ (m hx)).comp
        (tendsto_fst.prodMk ((df x hx).continuousAt.tendsto.comp tendsto_snd))
    have ll : Tendsto (fun z => L z.2) p (𝓝 (L x)) :=
      (dl x hx).continuousAt.tendsto.comp tendsto_snd
    exact (q.continuous.continuousAt.tendsto.comp
      ((eval_limit (eval_limit cc ll) ll).const_smul a)).smul
        ((ha x hx).continuousAt.tendsto.comp tendsto_snd)
  refine hj.exact_limit ho hc hn ?_
  filter_upwards [cd] with i hi
  let f x := (F x, L x)
  have dd (x) (hx : x ∈ U) : HasFDerivAt f ((α x).smulRight (b x, e x)) x :=
    (df x hx).prodMk (dl x hx)
  let H (z : E × E) := q (a • C i z.1 z.2 z.2)
  refine weighted_exact ho hc ha hs f (fun x => (b x, e x)) dd H (fun x hx => ?_)
  have hd : DifferentiableAt ℝ (fun z : E × E => C i z.1) (f x) :=
    DifferentiableAt.comp (f x) (hi _ (m hx)) differentiableAt_fst
  exact q.differentiableAt.comp _
    (((hd.clm_apply differentiableAt_snd).clm_apply differentiableAt_snd).const_smul a)

/-- The limit equations, including rank detection. -/
lemma rigid [CurvatureAPI] {l : Ultrafilter ι}
    (p : Patch g U)
    {F : E → E} {B : E → Lin} {a : ℝ}
    {C : ι → E → Bil} {C₀ : E → Bil} {V : Set E} (m : MapsTo F U V)
    (cj : Joint (l : Filter ι) V C C₀)
    (cd : ∀ᶠ i in (l : Filter ι), ∀ y ∈ V, DifferentiableAt ℝ (C i) y)
    (q : Cov) (detected : a ≠ 0 → ∀ x ∈ U, ∀ v, q (B x v) = 0 → B x v = 0)
    (nz : ∀ x ∈ U, B x ≠ 0)
    (df : ∀ x ∈ U, HasFDerivAt F (a • B x) x)
    (hd : ∀ x ∈ U, DifferentiableAt ℝ B x)
    (db : ∀ x ∈ U, ∀ u v : E, fderiv ℝ B x u v =
      B x (gam g x u v) - a • C₀ (F x) (B x u) (B x v)) :
    False := by
  obtain ⟨o, ho⟩ := p.nonempty
  let proj := ContinuousLinearMap.compL ℝ E E ℝ
  have dpi (t : Cov) x (hx : x ∈ U) :=
    (proj t).hasFDerivAt.comp x (hd x hx).hasFDerivAt
  by_cases ha0 : a = 0
  · -- Parallel case.
    have h (t : Cov) : (proj t) (B o) = 0 := by
      refine p.parallel (fun x hx => (dpi t x hx).differentiableAt) (fun x hx u v => ?_) o ho
      rw [(dpi t x hx).fderiv]
      change t (fderiv ℝ B x u v) = _
      rw [db x hx, ha0, zero_smul, sub_zero]
      rfl
    apply nz o ho
    ext u i
    exact DFunLike.congr_fun (h (pr i)) u
  -- Rank one. Factor B as L times α.
  let α := (proj q) ∘ B
  have ha x (hx : x ∈ U) : DifferentiableAt ℝ α x := (dpi q x hx).differentiableAt
  have hv x (hx : x ∈ U) : ∃ v, α x v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, α x v ≠ 0 := by
      by_contra! he
      exact nz x hx (ContinuousLinearMap.ext fun v =>
        detected ha0 x hx v (he v))
    exact ⟨(α x v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  obtain ⟨L, hl, hL⟩ := factor p.open_ hd ha (detected ha0) hv
  let D x := a • C₀ (F x) (L x) (L x)
  have db' x (hx : x ∈ U) u v :
      fderiv ℝ B x u v = B x (gam g x u v) - (α x u * α x v) • D x := by
    rw [db x hx, hL x hx u, map_smul, smul_apply, hL x hx v, map_smul, smul_smul (α x u),
      smul_comm a]
  have da x (hx : x ∈ U) u v :
      fderiv ℝ α x u v = α x (gam g x u v) - q (D x) * α x u * α x v := by
    rw [(dpi q x hx).fderiv]
    change q (fderiv ℝ B x u v) = _
    rw [db' x hx, map_sub, map_smul, smul_eq_mul, mul_comm _ (q _), ← mul_assoc]
    rfl
  have hs x (hx : x ∈ U) u v : fderiv ℝ α x u v = fderiv ℝ α x v u := by
    have hg := ((p.metric x hx).of_le (show 1 ≤ (2 : ℕ∞ω) from by decide)).christApply_symm
    rw [da x hx, da x hx, gam_apply, gam_apply, hg u v, mul_right_comm]
  have df' x (hx : x ∈ U) : HasFDerivAt F ((α x).smulRight (a • L x)) x := by
    refine (df x hx).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    change a • B x u = α x u • a • L x
    rw [hL x hx, smul_comm]
  let e x := q (D x) • L x - D x
  have dl x (hx : x ∈ U) : HasFDerivAt L ((α x).smulRight (e x)) x :=
    factor_derivative (hd x hx) (ha x hx) (hl x hx)
      (mem_of_superset (p.open_.mem_nhds hx) fun y => hL y)
      (hv x hx) (db' x hx) (da x hx)
  have hx := coefficient_exact p.open_ p.convex p.nonempty ha hs
    (a • L) e df' dl m cj cd a q
  have hz := untwist p ha _ hx da o ho
  obtain ⟨v, hv⟩ := hv o ho
  rw [hz] at hv
  exact zero_ne_one hv

end

/-! ## An interior estimate -/

open Metric

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Keeping the derivative steady by a bootstrap on its size.
Uses Mathlib's fencing lemma on a radiating segment. -/
lemma steady {f : E → X} {x : E} {r : ℝ}
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ closedBall x r, ‖f y‖ ≤ 2 * ‖f x‖ →
      ‖fderiv ℝ f y‖ * r < ‖f x‖ / 4) :
    ∀ y ∈ closedBall x r, ‖f y - f x‖ ≤ ‖f x‖ / 4 := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  let K := ‖f x‖ / 4
  let j (t : ℝ) := x + t • (y - x)
  have hj t (ht : t ∈ Icc (0 : ℝ) 1) : j t ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, show j t - x = t • (y - x) from add_sub_cancel_left ..,
      norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have hd' t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (j s) - f x) (fderiv ℝ f (j t) (y - x)) t := by
    have dj : HasDerivAt j (y - x) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (y - x)).const_add x)
    exact ((hd _ (hj t ht)).hasFDerivAt.comp_hasDerivAt t dj).sub_const _
  have hh : ‖f (j 1) - f x‖ ≤ K * 1 := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun t => K * t) (B' := fun _ => K)
      (by simp [j]) (fun t => by simpa using (hasDerivAt_id' t).const_mul K)
      (fun t ht he => ?_) (right_mem_Icc.mpr zero_le_one)
    refine (ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl hy).trans_lt
      (hb _ (hj t (Ico_subset_Icc_self ht)) ?_)
    apply (norm_le_norm_sub_add _ (f x)).trans
    rw [he]
    have h := mul_le_of_le_one_right (show 0 ≤ K by unfold K; positivity) ht.2.le
    unfold K at *
    linarith only [h, norm_nonneg (f x)]
  simpa [j] using hh

lemma small_slope {f : E → X} {x : E} {r d : ℝ} (hr : 0 < r)
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y)
    (h : ∀ y ∈ closedBall x r, ‖f y‖ ≤ d)
    {P : E →L[ℝ] X} (hb : ∀ y ∈ closedBall x r, ‖fderiv ℝ f y - P‖ ≤ ‖P‖ / 4) :
    r * ‖P‖ ≤ 3 * d := by
  have hx := mem_closedBall_self (x := x) hr.le
  have hd₀ := (norm_nonneg _).trans (h _ hx)
  have hp : ‖r • P‖ ≤ d + d + ‖P‖ / 4 * r := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun v hv => ?_)
    let y := x + r • v
    have he : y - x = r • v := add_sub_cancel_left ..
    have hn : ‖y - x‖ = r := by rw [he, norm_smul, hv, Real.norm_of_nonneg hr.le, mul_one]
    have hy : y ∈ closedBall x r := by rw [mem_closedBall, dist_eq_norm, hn]
    have hs := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le' hd hb hx hy
    rw [hn, he, map_smul] at hs
    exact (norm_le_norm_add_norm_sub (f y - f x) _).trans
      (add_le_add ((norm_sub_le ..).trans (add_le_add (h y hy) (h x hx))) hs)
  rw [norm_smul, Real.norm_of_nonneg hr.le] at hp
  linarith only [hp, hd₀]

end

/-- The normalized Hessian via the connection rule. Also handles
unnormalized by setting B=P. -/
def rhs (B : Lin) (G C : Bil) (P : Lin) : Bil :=
  let L := ContinuousLinearMap.compL ℝ E E E
  (L B).comp G - (L.flip B).comp (C.comp P)

lemma rhs_apply (B : Lin) (G C : Bil) (P : Lin) (u v : E) :
    rhs B G C P u v = B (G u v) - C (P u) (B v) := rfl

lemma rhs_bound {B : Lin} {G C : Bil} {P : Lin} {b g c p : ℝ}
    (hb : ‖B‖ ≤ b) (hg : ‖G‖ ≤ g) (hc : ‖C‖ ≤ c) (hp : ‖P‖ ≤ p) :
    ‖rhs B G C P‖ ≤ b * (g + c * p) := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg ((norm_nonneg _).trans hb)
    (add_nonneg ((norm_nonneg _).trans hg)
      (mul_nonneg ((norm_nonneg _).trans hc) ((norm_nonneg _).trans hp)))) fun u v => ?_
  rw [rhs_apply]
  have h1 := B.le_of_opNorm_le_of_le hb (G.le_of_opNorm₂_le_of_le hg
    (le_refl ‖u‖) (le_refl ‖v‖))
  have h2 := C.le_of_opNorm₂_le_of_le hc (P.le_of_opNorm_le hp u) (B.le_of_opNorm_le hb v)
  apply (norm_sub_le ..).trans
  exact (add_le_add h1 h2).trans (by apply le_of_eq; ring)

lemma comp_limit {ι : Type} {l : Filter ι} {X Y Z : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
    {A : ι → Y →L[ℝ] Z} {B : ι → X →L[ℝ] Y}
    {a : Y →L[ℝ] Z} {b : X →L[ℝ] Y}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => (A i).comp (B i)) l (𝓝 (a.comp b)) :=
  eval_limit (((ContinuousLinearMap.compL ℝ X Y Z).continuous.tendsto _).comp ha) hb

lemma rhs_limit {ι : Type} {l : Filter ι} {B P : ι → Lin} {G C : ι → Bil}
    {B₀ P₀ : Lin} {G₀ C₀ : Bil}
    (hb : Tendsto B l (𝓝 B₀)) (hg : Tendsto G l (𝓝 G₀))
    (hc : Tendsto C l (𝓝 C₀)) (hp : Tendsto P l (𝓝 P₀)) :
    Tendsto (fun i => rhs (B i) (G i) (C i) (P i)) l (𝓝 (rhs B₀ G₀ C₀ P₀)) :=
  let L := ContinuousLinearMap.compL ℝ E E E
  (comp_limit (L.continuous.tendsto _ |>.comp hb) hg).sub
    (comp_limit (L.flip.continuous.tendsto _ |>.comp hb) (comp_limit hc hp))

def step (k : ℕ) (R : ℝ) : ℝ := 1 / (100 * (k + 1) * R)

lemma step_pos (k : ℕ) {R : ℝ} (h : 0 < R) : 0 < step k R := by
  unfold step; positivity

lemma step_small (k : ℕ) {A R : ℝ} (ha : 0 < A) (h : A ≤ R) :
    step k R ≤ 1 / A := by
  have hk : 1 ≤ (100 : ℝ) * (k + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le ha
    (h.trans (le_mul_of_one_le_left (ha.le.trans h) hk))

lemma step_lt (k : ℕ) {M R : ℝ} (hm : 0 < M) (hr : 0 < R) :
    2 * M * (R + k * (2 * R)) * step k R < M / 4 := by
  unfold step
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h : 0 ≤ k * (M * R) := by positivity
  linarith only [h, mul_pos hm hr]

lemma step_check {k : ℕ} {M A : ℝ} (hm : 0 < M)
    (h : step k (max A M) * M ≤ 3 * radius k) : M ≤ A := by
  by_contra! h'
  rw [max_eq_right h'.le, step, radius, div_mul_eq_mul_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  linarith only [h, show 0 < M * (k + 1) by positivity]

/-- Local ratio conclusion. -/
def PairBound (K a b : ℝ) := a ≤ K * b ∧ b ≤ K * a

lemma PairBound.symm {K a b : ℝ} (h : PairBound K a b) : PairBound K b a :=
  ⟨h.2, h.1⟩

lemma PairBound.trans {K L a b c : ℝ} (hk : 0 < K) (hl : 0 < L)
    (h : PairBound K a b) (i : PairBound L b c) :
    PairBound (K * L) a c := by
  constructor
  · rw [mul_assoc]; exact h.1.trans (mul_le_mul_of_nonneg_left i.1 hk.le)
  · rw [mul_comm K, mul_assoc]; exact i.2.trans (mul_le_mul_of_nonneg_left h.2 hl.le)

variable {k : ℕ} {U : Set E}

namespace Field
variable [CurvatureAPI] {c : ℝ} {g h : E → Mat 4 4} {C : E → Bil} {q : Cov}
  {F : E → E} (w : Field k U c g h C q F) {x : E}
include w

lemma has (ho : IsOpen U) (hc : c ≠ 0) (hx : x ∈ U) (hg : (g x).det ≠ 0) :
    HasFDerivAt (fderiv ℝ F)
      (rhs (fderiv ℝ F x) (gam g x) (C (F x)) (fderiv ℝ F x)) x := by
  have hd := ((w.smooth _ hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u =>
    ContinuousLinearMap.ext fun v => w.rule ho hc hx hg u v)

lemma scaled (ho : IsOpen U) (hc : c ≠ 0) (hx : x ∈ U) (hg : (g x).det ≠ 0) (b : ℝ) :
    HasFDerivAt (fun y => b • fderiv ℝ F y)
      (rhs (b • fderiv ℝ F x) (gam g x) (C (F x)) (fderiv ℝ F x)) x := by
  refine ((w.has ho hc hx hg).const_smul b).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp only [rhs_apply, smul_apply, smul_sub, map_smul]

/-- Interior bound and nonconcentration for the derivative. -/
lemma interior (ho : IsOpen U) (hc : c ≠ 0) {A : ℝ} (ha : 0 < A)
    (hroom : ∀ y ∈ closedBall x (1 / A), y ∈ U ∧ (g y).det ≠ 0 ∧ ‖gam g y‖ ≤ A) :
    ‖fderiv ℝ F x‖ ≤ A ∧ ∀ y ∈ closedBall x (step k A),
      PairBound 2 ‖fderiv ℝ F x‖ ‖fderiv ℝ F y‖ := by
  let M := ‖fderiv ℝ F x‖
  let R := max A M
  have har : A ≤ R := le_max_left ..
  have hr := ha.trans_le har
  have hr' := step_pos k hr
  have room y (hy : y ∈ closedBall x (step k R)) :=
    hroom y (closedBall_subset_closedBall (step_small k ha har) hy)
  obtain ⟨hx, hg, _⟩ := room x (mem_closedBall_self hr'.le)
  have hm : 0 < M := w.derivative_pos hc hx hg
  have hd y (hy : y ∈ closedBall x (step k R)) :=
    w.has ho hc (room y hy).1 (room y hy).2.1
  have hb : ∀ y ∈ closedBall x (step k R),
      ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ M / 4 := by
    refine steady (fun y hy => (hd y hy).differentiableAt) (fun y hy hsmall => ?_)
    rw [(hd y hy).fderiv]
    have hb := w.test.small _ (w.inside (room y hy).1)
    have hp : ‖fderiv ℝ F y‖ ≤ 2 * R := hsmall.trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
    exact (mul_le_mul_of_nonneg_right (rhs_bound hsmall ((room y hy).2.2.trans har)
      hb hp) hr'.le).trans_lt (step_lt k hm hr)
  have hma : M ≤ A := step_check (k := k) hm (small_slope hr'
    (fun y hy => (w.smooth _ (room y hy).1).differentiableAt (by decide))
    (fun y hy => w.small _ (room y hy).1) hb)
  refine ⟨hma, ?_⟩
  rw [← (show R = A from max_eq_left hma)]
  intro y hy
  have h := (abs_norm_sub_norm_le _ _).trans (hb y hy)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold M at hm h1 h2
  constructor <;> linarith only [h1, h2, hm]

end Field

/-! ## Extracting convergent families -/

variable {ι : Type}

lemma slice {l : Filter ι} {x : E} {p : ι × E → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) : ∀ᶠ i in l, p (i, x) :=
  h.curry.mono fun _ hi => hi.self_of_nhds

lemma uniform {l : Filter ι} {x : E} {p : ι × E → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, p z) :
    ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ closedBall x r, p (i, y) := by
  obtain ⟨s, hs, t, ht, h'⟩ := mem_prod_iff.mp h
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp ht
  exact ⟨r, hr, mem_of_superset hs fun _ hi y hy => h' ⟨hi, hr' hy⟩⟩

section
variable {X : Type} [NormedAddCommGroup X] [ProperSpace X] {l : Ultrafilter ι}

lemma extract {f : ι → E → X}
    (bound : ∀ x ∈ U, ∃ K, ∀ᶠ i in (l : Filter ι), ‖f i x‖ ≤ K)
    (lip : ∀ x ∈ U, ∃ K, ∀ᶠ z in (l : Filter ι) ×ˢ 𝓝 x,
      ‖f z.1 z.2 - f z.1 x‖ ≤ K * ‖z.2 - x‖) :
    ∃ f₀, Joint l U f f₀ := by
  refine ⟨fun x => limUnder (l : Filter ι) (fun i => f i x), fun x hx => ?_⟩
  obtain ⟨_, hb⟩ := bound x hx
  obtain ⟨K, hK⟩ := lip x hx
  refine ((bounded_ultralimit hb).comp tendsto_fst).congr_dist ?_
  have hy : Tendsto Prod.snd ((l : Filter ι) ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hz : Tendsto (fun z => K * ‖z.2 - x‖) ((l : Filter ι) ×ˢ 𝓝 x) (𝓝 0) := by
    simpa using ((hy.sub_const x).norm.const_mul K)
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hK.mono fun _ hi => by rw [dist_comm, dist_eq_norm]; exact hi) hz

lemma extract' [NormedSpace ℝ X] {f : ι → E → X}
    (bound : ∀ x ∈ U, ∃ K, ∀ᶠ i in (l : Filter ι), ‖f i x‖ ≤ K)
    (der : ∀ x ∈ U, ∃ K, ∀ᶠ z in (l : Filter ι) ×ˢ 𝓝 x,
      DifferentiableAt ℝ (f z.1) z.2 ∧ ‖fderiv ℝ (f z.1) z.2‖ ≤ K) :
    ∃ f₀, Joint l U f f₀ := by
  apply extract bound
  intro x hx
  obtain ⟨K, hK⟩ := der x hx
  obtain ⟨r, hr, hr'⟩ := uniform hK
  refine ⟨K, ?_⟩
  filter_upwards [tendsto_fst.eventually hr', tendsto_snd.eventually
    (eventually_mem_set.mpr (closedBall_mem_nhds x hr))] with z hi hy
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hi y hy).1) (fun y hy => (hi y hy).2) (mem_closedBall_self hr.le) hy

end

/-- Counterexample data at a fixed level. -/
structure Family (l : Ultrafilter ι) (k : ℕ) (U : Set E) (g₀ : E → Mat 4 4) where
  patch : Patch g₀ U
  o : E
  inside : o ∈ U
  c : ι → ℝ
  g : ι → E → Mat 4 4
  h : ι → E → Mat 4 4
  C : ι → E → Bil
  q : ι → Cov
  F : ι → E → E
  zero : Tendsto c l (𝓝 0)
  tends : ∀ x ∈ U, TendsCAt 1 l g g₀ x
  fields : ∀ᶠ i in (l : Filter ι), c i ≠ 0 ∧ Field k U (c i) (g i) (h i) (C i) (q i) (F i)

namespace Family

variable {l : Ultrafilter ι} {g₀ : E → Mat 4 4} (s : Family l k U g₀)
local notation "μ" => (l : Filter ι)

abbrev P (i : ι) := fderiv ℝ (s.F i)
def a (i : ι) := ‖s.P i s.o‖
def B (i : ι) (x : E) : Lin := (s.a i)⁻¹ • s.P i x

lemma symbols : Joint μ U (fun i => gam (s.g i)) (gam g₀) :=
  fun x hx => (gam_tends (k := 0) (s.tends x hx) (s.patch.metric x hx).det_ne).tendsto

lemma ok (x) (hx : x ∈ U) :
    ∀ᶠ z in μ ×ˢ 𝓝 x, z.2 ∈ U ∧ (s.g z.1 z.2).det ≠ 0 := by
  have hd : Tendsto (fun z => (s.g z.1 z.2).det) (μ ×ˢ 𝓝 x) (𝓝 (g₀ x).det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp (s.tends x hx).tendsto
  exact (tendsto_snd.eventually (eventually_mem_set.mpr (s.patch.open_.mem_nhds hx))).and
    (hd.eventually_ne (s.patch.metric x hx).det_ne)

lemma pos : ∀ᶠ i in μ, 0 < s.a i := by
  filter_upwards [s.fields, slice (s.ok _ s.inside)] with i hi hi'
  exact hi.2.derivative_pos hi.1 s.inside hi'.2

section
variable [CurvatureAPI]

lemma near (x) (hx : x ∈ U) : ∃ p, ∀ᶠ z in μ ×ˢ 𝓝 x,
    ‖s.P z.1 z.2‖ ≤ p ∧ PairBound 2 ‖s.P z.1 x‖ ‖s.P z.1 z.2‖ := by
  obtain ⟨K, hK⟩ := small_near (s.symbols x hx)
  obtain ⟨r, hr, hr'⟩ := uniform ((s.ok x hx).and hK)
  let A := max (1 / r) K
  have ha' : 1 / r ≤ A := le_max_left ..
  have ha := (one_div_pos.mpr hr).trans_le ha'
  have hd : 1 / A ≤ r := (one_div_le ha hr).mpr ha'
  refine ⟨2 * A, ?_⟩
  filter_upwards [tendsto_fst.eventually (s.fields.and hr'), tendsto_snd.eventually
    (eventually_mem_set.mpr (closedBall_mem_nhds x (step_pos k ha)))] with z hi hy
  obtain ⟨⟨hc, w⟩, hi⟩ := hi
  have room y (hy : y ∈ closedBall x (1 / A)) := hi y (closedBall_subset_closedBall hd hy)
  obtain ⟨hb, hp⟩ := w.interior (x := x) s.patch.open_ hc ha (fun y hy =>
    let H := room y hy
    ⟨H.1.1, H.1.2, H.2.trans (le_max_right ..)⟩)
  exact ⟨(hp _ hy).2.trans (mul_le_mul_of_nonneg_left hb (by norm_num)), hp _ hy⟩

/-- Propagating the ratio estimate by connectedness. -/
lemma path (x) (hx : x ∈ U) :
    ∃ K > (0 : ℝ), ∀ᶠ i in μ, PairBound K (s.a i) ‖s.P i x‖ := by
  let P (x y) := ∃ K > (0 : ℝ), ∀ᶠ i in μ, PairBound K ‖s.P i x‖ ‖s.P i y‖
  refine s.patch.convex.isPreconnected.induction₂ P ?_ ?_ ?_ s.inside hx
  · intro u hu
    obtain ⟨_, h⟩ := s.near u hu
    obtain ⟨r, hr, hr'⟩ := uniform h
    apply mem_of_superset (nhdsWithin_le_nhds (closedBall_mem_nhds _ hr))
    exact fun v hv => ⟨2, by norm_num, hr'.mono fun _ hi => (hi _ hv).2⟩
  · rintro u v w _ _ _ ⟨K, hK, h⟩ ⟨L, hL, i⟩
    exact ⟨K * L, mul_pos hK hL, (h.and i).mono fun _ hi => PairBound.trans hK hL hi.1 hi.2⟩
  · rintro u v _ _ ⟨K, hK, h⟩
    exact ⟨K, hK, h.mono fun _ hi => hi.symm⟩

lemma bounds (x) (hx : x ∈ U) :
    ∃ K, ∀ᶠ z in μ ×ˢ 𝓝 x, ‖s.B z.1 z.2‖ ≤ K ∧ 1 ≤ K * ‖s.B z.1 z.2‖ := by
  obtain ⟨K, hK, h⟩ := s.path x hx
  obtain ⟨_, h'⟩ := s.near x hx
  refine ⟨K * 2, ?_⟩
  filter_upwards [tendsto_fst.eventually s.pos, tendsto_fst.eventually h, h'] with z ha hi hi'
  obtain ⟨hl, hu⟩ := PairBound.trans hK (by norm_num) hi hi'.2
  rw [B, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, inv_mul_eq_div,
    div_le_iff₀ ha, ← mul_div_assoc, one_le_div ha]
  exact ⟨hu, hl⟩

lemma map_limit : ∃ F₀, Joint μ U s.F F₀ := by
  refine extract' (fun x hx => ⟨_, s.fields.mono fun _ hi => hi.2.small _ hx⟩)
    (fun x hx => ?_)
  obtain ⟨p, hp⟩ := s.near x hx
  refine ⟨p, ?_⟩
  filter_upwards [hp, s.ok x hx, tendsto_fst.eventually s.fields] with z hi ho hw
  exact ⟨(hw.2.smooth _ ho.1).differentiableAt (by decide), hi.1⟩

def dB (i : ι) (x : E) :=
  rhs (s.B i x) (gam (s.g i) x) (s.C i (s.F i x)) (s.P i x)

lemma scaled (x) (hx : x ∈ U) :
    ∀ᶠ z in μ ×ˢ 𝓝 x, HasFDerivAt (s.B z.1) (s.dB z.1 z.2) z.2 := by
  filter_upwards [s.ok x hx, tendsto_fst.eventually s.fields] with z ho hw
  exact hw.2.scaled s.patch.open_ hw.1 ho.1 ho.2 _

lemma scaled_limit : ∃ B₀, Joint μ U s.B B₀ := by
  apply extract'
  · intro x hx
    obtain ⟨b, hb⟩ := s.bounds x hx
    exact ⟨b, (slice hb).mono fun _ hi => hi.1⟩
  · intro x hx
    obtain ⟨b, hb⟩ := s.bounds x hx
    obtain ⟨p, hp⟩ := s.near x hx
    obtain ⟨g, hg⟩ := small_near (s.symbols x hx)
    refine ⟨b * (g + k * p), ?_⟩
    filter_upwards [hb, hp, hg, s.ok x hx, tendsto_fst.eventually s.fields, s.scaled x hx]
      with z hb' hp' hg' ho hw hd
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv]
    exact rhs_bound hb'.1 hg' (hw.2.test.small _ (hw.2.inside ho.1)) hp'.1

lemma derivative_limit {B₀} (hB : Joint μ U s.B B₀) :
    ∃ a₀ : ℝ, Joint μ U s.P (fun x => a₀ • B₀ x) := by
  obtain ⟨p, hp⟩ := s.near _ s.inside
  have ha := bounded_ultralimit (f := s.a) (K := p) ((slice hp).mono fun _ hi => by
    rw [a, Real.norm_of_nonneg (norm_nonneg _)]
    exact hi.1)
  refine ⟨_, fun x hx => ((ha.comp tendsto_fst).smul (hB x hx)).congr' ?_⟩
  exact (tendsto_fst.eventually s.pos).mono fun _ hi => smul_inv_smul₀ hi.ne' _

lemma nz {B₀} (hB : Joint μ U s.B B₀) (x) (hx : x ∈ U) :
    B₀ x ≠ 0 := by
  obtain ⟨K, h⟩ := s.bounds x hx
  have hb : 1 ≤ K * ‖B₀ x‖ := ge_of_tendsto ((hB x hx).norm.const_mul K)
    (h.mono fun _ hi => hi.2)
  intro he
  norm_num [he] at hb

end

def target (k : ℕ) := {x : E | ‖x‖ < 2 * radius k}

lemma maps {F₀} (hf : Joint μ U s.F F₀) :
    MapsTo F₀ U (target k) := by
  intro x hx
  have hh := le_of_tendsto (hf.point x hx).norm (s.fields.mono fun _ hi => hi.2.small _ hx)
  exact hh.trans_lt (by linarith only [radius_pos k])

lemma target_limit : ∃ C₀, Joint μ (target k) s.C C₀ := by
  refine extract (fun x hx => ⟨k, s.fields.mono fun _ hi => hi.2.test.small _ hx⟩)
    (fun x hx => ⟨k, ?_⟩)
  have hn : ∀ᶠ y in 𝓝 x, ‖y‖ < 2 * radius k :=
    continuous_norm.continuousAt.eventually_lt_const hx
  filter_upwards [tendsto_snd.eventually hn, tendsto_fst.eventually s.fields] with z hy hi
  exact hi.2.test.lip _ _ hy hx

/-- Passing to the limit in the aperture estimate. -/
lemma detect {P₀} (hp : Joint μ U s.P P₀) :
    ∃ q₀ : Cov, ∀ x ∈ U, ∀ v, q₀ (P₀ x v) = 0 → P₀ x v = 0 := by
  let q₀ := limUnder μ s.q
  have hq : Tendsto s.q μ (𝓝 q₀) :=
    bounded_ultralimit (K := k) (s.fields.mono fun _ hi => hi.2.test.bound_q)
  refine ⟨q₀, fun x hx v hv => ?_⟩
  have hl := eval_limit (hp.point x hx) (tendsto_const_nhds (x := v))
  have hg := ((s.tends x hx).tendsto_apply tendsto_const_nhds).bil
    (tendsto_const_nhds (x := v)) (tendsto_const_nhds (x := v))
  have hb := (((eval_limit hq hl).pow 2).add ((s.zero.pow 2).mul hg).abs).const_mul (k : ℝ)
  have he := le_of_tendsto_of_tendsto (hl.norm.pow 2) hb
    (s.fields.mono fun _ hi => hi.2.aperture hx v)
  have : ‖P₀ x v‖ ^ 2 ≤ 0 := by simpa [hv] using he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (this.antisymm (sq_nonneg _)))

lemma limit_rhs {P₀ B₀ C₀ F₀} (hp : Joint μ U s.P P₀) (hb : Joint μ U s.B B₀)
    (hc : Joint μ (target k) s.C C₀) (hf : Joint μ U s.F F₀) :
    Joint μ U s.dB (fun x => rhs (B₀ x) (gam g₀ x) (C₀ (F₀ x)) (P₀ x)) := by
  intro x hx
  have hh : Tendsto (fun z => s.C z.1 (s.F z.1 z.2)) (μ ×ˢ 𝓝 x) (𝓝 (C₀ (F₀ x))) :=
    (hc _ (s.maps hf hx)).comp (tendsto_fst.prodMk (hf x hx))
  exact rhs_limit (hb x hx) (s.symbols x hx) hh (hp x hx)

/-! ## Contradiction and conclusion -/

include s in
lemma impossible [CurvatureAPI] : False := by
  obtain ⟨F₀, hf⟩ := s.map_limit
  obtain ⟨B₀, hb⟩ := s.scaled_limit
  obtain ⟨a₀, hp⟩ := s.derivative_limit hb
  obtain ⟨C₀, hc⟩ := s.target_limit
  obtain ⟨q, hq⟩ := s.detect hp
  have df : ∀ x ∈ U, HasFDerivAt F₀ (a₀ • B₀ x) x := by
    refine hp.der s.patch.open_ hf.point (fun x hx => ?_)
    filter_upwards [s.ok x hx, tendsto_fst.eventually s.fields] with z ho hi
    exact ((hi.2.smooth _ ho.1).differentiableAt (by decide)).hasFDerivAt
  have db := (s.limit_rhs hp hb hc hf).der s.patch.open_ hb.point s.scaled

  refine rigid s.patch (s.maps hf) hc
    (s.fields.mono fun _ hi y hy => hi.2.test.diff y hy) q ?_ (s.nz hb)
    df (fun x hx => (db x hx).differentiableAt) ?_
  · intro ha x hx v hv
    have he := hq x hx v (by rw [smul_apply, map_smul, hv, smul_zero])
    exact (smul_eq_zero.mp he).resolve_left ha
  · intro x hx u v
    rw [(db x hx).fderiv, rhs_apply, smul_apply, map_smul, smul_apply]

end Family

public theorem api [CurvatureAPI] : API where
  no_removable := not_removable
  archive := by
    intro ι l n x r hr g good nok c hc G h
    have p : Patch g (ball x r) := by
      refine ⟨isOpen_ball, convex_ball .., ⟨x, mem_ball_self hr⟩, fun y hy =>
        ⟨(good y hy).1, ?_, (good y hy).2.det_ne⟩, nok⟩
      exact mem_of_superset (isOpen_ball.mem_nhds hy)
        fun z hz => (good z hz).2.isSymm

    refine (eventually_all_finite (finite_Iic n)).mpr (fun k _ => ?_)
    suffices ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ᶠ i in (u : Filter ι),
        ¬ ∃ h C q, ∃ F : E → E, Test k h C q ∧
          ∀ y ∈ (fun z => c i • z) '' ball x r,
            ‖F y‖ ≤ radius k ∧ ContDiffAt ℝ 2 F y ∧ G i y = Coord.pullback F h y
      from mem_iff_ultrafilter.mpr this
    intro u hu
    refine Ultrafilter.eventually_not.mpr fun H => ?_
    obtain ⟨h', H⟩ := H.choice
    obtain ⟨C, H⟩ := H.choice
    obtain ⟨q, H⟩ := H.choice
    obtain ⟨F, H⟩ := H.choice
    have hcu := hc.mono_left hu
    refine Family.impossible (l := u) (k := k) {
      patch := p
      o := x
      inside := mem_ball_self hr
      c := c
      g := fun i y => G i (c i • y)
      h := h'
      C := C
      q := q
      F := fun i y => F i (c i • y)
      zero := hcu.mono_right nhdsWithin_le_nhds
      tends := fun y hy => (h y hy).filter_mono hu
      fields := ?_ }
    have hn : ∀ᶠ i in (u : Filter ι), c i ≠ 0 := hcu self_mem_nhdsWithin
    exact (hn.and H).mono fun i hi => ⟨hi.1, field_zoom (G i) hi.2.1 hi.2.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Obstruct.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct
