module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Normal Cartan geometry

The basic computation. Deducing connection and curvature formulas in an
arbitrary gauge; canonical framing and normality. Invariant characterization of
scale tractors; coordinate and gauge covariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix

variable {A : Conn} {x : V 4}

/-! ## Frame formulas -/

def diffE (A : Conn) (x : V 4) (i j : Fin 4) : V 6 :=
  D A (fun z => e (A z) j) x i

lemma sch_apply (A : Conn) (x : V 4) (i j : Fin 4) :
    sch A x i j = -pair (Y (A x)) (diffE A x i j) := rfl

lemma gram_eq (A : Conn) (x : V 4) : gram (e (A x)) = toMetric A x := rfl

lemma pair_frame (A : Conn) (x : V 4) (i j : Fin 4) :
    pair (e (A x) i) (e (A x) j) = toMetric A x i j := rfl

lemma pair_D_of_const (i : Fin 4) {u v : V 4 → V 6} {c : ℝ}
    (hs : skew (A x i))
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (h : ∀ᶠ z in 𝓝 x, pair (u z) (v z) = c) :
    pair (u x) (D A v x i) = -pair (v x) (D A u x i) := by
  rw [pair_comm (v x)]
  exact eq_neg_of_add_eq_zero_right (by
    rw [← pd_pair_D hs hu hv, Filter.EventuallyEq.pd_eq (g := fun _ => c) h, pd_const])

namespace Regular

lemma met {k : ℕ∞ω} (ha : Regular A k x) : Coord.IsMetricAt k (toMetric A) x :=
  ha.isMetricAt

section
variable (ha : Regular A 1 x)
include ha

lemma diff : DifferentiableAt ℝ A x := ha.cd.differentiableAt one_ne_zero

lemma diff_frame (j : Fin 4) : DifferentiableAt ℝ (fun z => e (A z) j) x :=
  (contDiffAt_pi.mp (cd_e ha.cd) j).differentiableAt one_ne_zero

lemma diff_Y : DifferentiableAt ℝ (fun z => Y (A z)) x :=
  (cd_Y ha.cd ha.good.det).differentiableAt one_ne_zero

lemma K_eq (i j : Fin 4) : K A x i j = diffE A x i j - diffE A x j i :=
  (D_e_comm ha.diff i j).symm

lemma sch_anti (i j : Fin 4) :
    sch A x i j - sch A x j i = -pair (Y (A x)) (K A x i j) := by
  rw [ha.K_eq, pair_sub_right, sch_apply, sch_apply]
  abel

lemma sch_symm (hk : K A x = 0) : (sch A x).IsSymm :=
  IsSymm.ext_iff.mpr fun i j => sub_eq_zero.mp (by
    simp only [ha.sch_anti, hk, Pi.zero_apply, pair_zero_right, neg_zero])

lemma pd_metric (i j l : Fin 4) :
    pd i (toMetric A) x j l =
      pair (e (A x) l) (diffE A x i j) + pair (e (A x) j) (diffE A x i l) := by
  rw [← pd_matrix_elem (ha.met.contDiffAt.differentiableAt one_ne_zero),
    pair_comm (e (A x) l)]
  exact pd_pair_D (ha.good.sk i) (ha.diff_frame j) (ha.diff_frame l)

lemma X_diffE (i j : Fin 4) : pair X (diffE A x i j) = -toMetric A x i j := by
  rw [diffE, pair_D_of_const i (ha.good.sk i) (differentiableAt_const X) (ha.diff_frame j)
    (ha.eventually_good.mono fun _ hz => hz.basis.orth j), D_X, pair_comm, pair_frame]

lemma horizontal_diffE (i j : Fin 4) :
    horizontal (e (A x)) (diffE A x i j) =
      (fun k => Coord.christ (toMetric A) x k i j) + contorsion (e (A x)) (K A x) i j := by
  funext k
  simp only [Pi.add_apply, horizontal, contorsion, mulVec, dotProduct, gram_eq,
    Coord.christ, ha.K_eq, pair_sub_right, ha.pd_metric]
  tensor_ring!

lemma diffE_eq (i j : Fin 4) :
    diffE A x i j =
      evalOne (e (A x)) ((fun k => Coord.christ (toMetric A) x k i j) +
        contorsion (e (A x)) (K A x) i j) -
      toMetric A x i j • Y (A x) - sch A x i j • X := by
  refine (ha.good.basis.decomp _).trans ?_
  rw [ha.horizontal_diffE, sch_apply, ha.X_diffE, neg_smul, neg_smul]
  abel

lemma diffE_of_K (hk : K A x = 0) (i j : Fin 4) :
    diffE A x i j =
      evalOne (e (A x)) (fun k => Coord.christ (toMetric A) x k i j) -
      toMetric A x i j • Y (A x) - sch A x i j • X := by
  have h : contorsion (e (A x)) (K A x) i j = 0 := by
    simp [hk, contorsion, pair_zero_right, ← Pi.zero_def]
  rw [ha.diffE_eq, h, add_zero]

lemma D_Y_frame (i j : Fin 4) :
    pair (e (A x) j) (D A (fun z => Y (A z)) x i) = sch A x i j :=
  pair_D_of_const i (ha.good.sk i) (ha.diff_frame j) ha.diff_Y
    (ha.eventually_good.mono fun _ hz => hz.basis.orth_y' j)

lemma D_Y_X (i : Fin 4) : pair X (D A (fun z => Y (A z)) x i) = 0 := by
  rw [pair_D_of_const i (ha.good.sk i) (differentiableAt_const X) ha.diff_Y
    (ha.eventually_good.mono fun _ hz => hz.basis.unit), D_X, ha.good.basis.orth_y, neg_zero]

lemma D_Y_Y (i : Fin 4) : pair (Y (A x)) (D A (fun z => Y (A z)) x i) = 0 :=
  (show ∀ r : ℝ, r = -r → r = 0 by intro r hr; linear_combination hr / 2) _ <|
    pair_D_of_const i (ha.good.sk i) ha.diff_Y ha.diff_Y
      (ha.eventually_good.mono fun _ hz => hz.basis.null_y)

lemma D_Y_eq (i : Fin 4) :
    D A (fun z => Y (A z)) x i =
      evalOne (e (A x)) ((toMetric A x)⁻¹ *ᵥ sch A x i) := by
  refine (ha.good.basis.decomp _).trans ?_
  rw [ha.D_Y_X, ha.D_Y_Y, zero_smul, zero_smul, zero_add, zero_add]
  simp only [horizontal, ha.D_Y_frame, gram_eq]

end

/-! ## Curvature -/

lemma D_diffE (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) (i j k : Fin 4) :
    D A (fun z => diffE A z j k) x i =
      (∑ m, (pd i (Coord.christ (toMetric A)) x m j k • e (A x) m +
        Coord.christ (toMetric A) x m j k • diffE A x i m)) -
      (pd i (toMetric A) x j k • Y (A x) + toMetric A x j k • D A (fun z => Y (A z)) x i) -
      (pd i (sch A) x j k • X + sch A x j k • e (A x) i) := by
  have h : Regular A 1 x := ha.of_le (by decide)
  have dg := h.met.contDiffAt.differentiableAt one_ne_zero
  have dp := (cd_sch (k := 1) ha.cd ha.good.det).differentiableAt one_ne_zero
  have dc := (ha.met.christ_contDiffAt (s := 1) le_rfl).differentiableAt one_ne_zero
  have dc' (m : Fin 4) := differentiableAt_pi.mp dc m
  have dc'' (m : Fin 4) := differentiableAt_pi.mp (dc' m) j
  have dc₃ (m : Fin 4) := differentiableAt_pi.mp (dc'' m) k
  have dm m := (dc₃ m).fun_smul (h.diff_frame m)
  have dy := (dg.matrix_elem j k).fun_smul h.diff_Y
  have dx := (dp.matrix_elem j k).fun_smul (differentiableAt_const X)
  have ds := DifferentiableAt.fun_sum (u := Finset.univ) (fun m _ => dm m)
  rw [D_congr rfl (Eventually.mp hk ((h.eventually (by decide)).mono
    fun z hz ez => hz.diffE_of_K ez j k))]
  simp only [evalOne]
  rw [D_sub (ds.fun_sub dy) dx, D_sub ds dy, D_sum (fun m _ => dm m),
    D_smul (dg.matrix_elem j k) h.diff_Y, D_smul (dp.matrix_elem j k) (differentiableAt_const X),
    pd_matrix_elem dg, pd_matrix_elem dp, D_X]
  simp only [D_smul (dc₃ _) (h.diff_frame _), pd_apply (dc'' _), pd_apply (dc' _), pd_apply dc]
  rfl

lemma F_e (ha : Regular A 2 x) (i j k : Fin 4) :
    F A x i j *ᵥ e (A x) k =
      D A (fun z => diffE A z j k) x i - D A (fun z => diffE A z i k) x j :=
  (D_comm (ha.cd.differentiableAt (by decide)) (contDiffAt_pi.mp (cd_e ha.cd) k) i j).symm

lemma wCurv_form (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    wCurv A x = Coord.riemann (toMetric A) x - kulkarni (toMetric A x) (sch A x) := by
  have h : Regular A 1 x := ha.of_le (by decide)
  have b := ha.good.basis
  funext l k i j
  simp only [wCurv, ha.F_e, ha.D_diffE hk, h.diffE_of_K hk.self_of_nhds, evalOne,
    pair_sub_right, pair_sum_right, pair_add_right, pair_smul_right,
    pair_frame, h.D_Y_frame, b.orth', b.orth_y',
    Pi.sub_apply, kulkarni, Coord.riemann, Coord.riemannUp]
  tensor_ring! [ha.met.isSymm.apply, (h.sch_symm hk.self_of_nhds).apply]

lemma Y_F_e [CurvatureAPI] (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (i j k : Fin 4) :
    pair (Y (A x)) (F A x i j *ᵥ e (A x) k) =
      -(Coord.nabla (toMetric A) (sch A) x i j k - Coord.nabla (toMetric A) (sch A) x j i k) := by
  have h : Regular A 1 x := ha.of_le (by decide)
  have b := ha.good.basis
  have hp (i j : Fin 4) : pair (Y (A x)) (diffE A x i j) = -sch A x i j :=
    (neg_neg _).symm
  simp only [ha.F_e, ha.D_diffE hk, pair_sub_right, pair_sum_right, pair_add_right,
    pair_smul_right, hp, b.unit', b.null_y, b.orth_y, h.D_Y_Y, Coord.nabla]
  tensor_ring! [h.met.christ_symm]

end Regular

/-- Ricci-like contraction of tractor curvature. -/
def zCurv (A : Conn) (x : V 4) : Mat 4 4 :=
  Matrix.of fun k j => ∑ i, ∑ l, (toMetric A x)⁻¹ i l * wCurv A x l k i j

/-- Ricci corresponding to a Schouten slot. -/
def ricSlot (g p : Mat 4 4) : Mat 4 4 :=
  (2 : ℝ) • p + metricTrace g p • g

lemma metricTrace_add (g p q : Mat 4 4) :
    metricTrace g (p + q) = metricTrace g p + metricTrace g q := by
  simp only [metricTrace, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma ricSlot_injective {g : Mat 4 4} (gs : g.IsSymm) (gd : g.det ≠ 0) :
    Function.Injective (ricSlot g) := by
  intro p q h
  unfold ricSlot at h
  have e := congrArg (metricTrace g) h
  simp only [metricTrace_add, metricTrace_smul_right, metricTrace_self gs gd] at e
  have t : metricTrace g p = metricTrace g q := by linear_combination e / 6
  rw [t] at h
  exact smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0) (add_right_cancel h)

lemma ricSlot_const {g : Mat 4 4} (gs : g.IsSymm) (gd : g.det ≠ 0) (r : ℝ) :
    ricSlot g (r • g) = (6*r) • g := by
  rw [ricSlot, metricTrace_smul_right, metricTrace_self gs gd, smul_smul, ← add_smul]
  congr 1
  ring

lemma ricSlot_schouten {g : V 4 → Mat 4 4} {k : ℕ∞ω} (hg : Coord.IsMetricAt k g x) :
    ricSlot (g x) (Coord.schouten g x) = Coord.ricci g x :=
  hg.ricci_schouten.symm

namespace Regular

lemma zCurv_form (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    zCurv A x = Coord.ricci (toMetric A) x - ricSlot (toMetric A x) (sch A x) := by
  ext k j
  simp only [zCurv, ha.wCurv_form hk, of_apply, Pi.sub_apply,
    mul_sub, Finset.sum_sub_distrib, ricSlot, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Coord.ricci_eq ha.met.det_ne, kulkarni_trace ha.met.isSymm ha.met.det_ne,
    mul_comm (toMetric A x k j)]
  rfl

lemma zCurv_zero_iff (ha : Regular A 2 x) (hk : ∀ᶠ z in 𝓝 x, K A z = 0) :
    zCurv A x = 0 ↔ sch A x = Coord.schouten (toMetric A) x := by
  rw [ha.zCurv_form hk, sub_eq_zero, ← ricSlot_schouten ha.met,
    (ricSlot_injective ha.met.isSymm ha.met.det_ne).eq_iff, eq_comm]

lemma e_L (ha : Regular A 1 x) (k j : Fin 4) :
    pair (e (A x) k) (L A x j) = -zCurv A x k j := by
  simp only [L, zCurv, of_apply, pair_sum_right, pair_smul_right,
    ← Finset.sum_neg_distrib, wCurv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [(ha.skew_F i j).pair_right, pair_comm, mul_neg]; rfl

lemma zCurv_zero (ha : Regular A 1 x) (hl : L A x = 0) : zCurv A x = 0 := by
  ext
  rw [← neg_neg (zCurv _ _ _ _), ← ha.e_L, hl, Pi.zero_apply, pair_zero_right, neg_zero]
  rfl

lemma orth_L (ha : Regular A 1 x) {v : V 6} (hv : ∀ i j, F A x i j *ᵥ v = 0)
    (j : Fin 4) : pair v (L A x j) = 0 := by
  simp only [L, pair_sum_right, pair_smul_right]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  rw [(ha.skew_F i j).pair_right, hv, pair_zero_left, neg_zero, mul_zero]

lemma X_L (ha : Regular A 1 x) (hk : K A x = 0) (j : Fin 4) :
    pair X (L A x j) = 0 :=
  ha.orth_L (fun i j => show K A x i j = 0 by rw [hk]; rfl) j

lemma L_zero (ha : Regular A 1 x) (hk : K A x = 0) (hz : zCurv A x = 0)
    (hy : ∀ j, pair (Y (A x)) (L A x j) = 0) :
    L A x = 0 := by
  funext j
  change L A x j = 0
  exact ha.good.basis.ext_pair (by rw [ha.X_L hk, pair_zero_right])
    (by rw [hy, pair_zero_right])
    fun k => by rw [ha.e_L, hz, pair_zero_right, Matrix.zero_apply, neg_zero]

lemma curvature_nf (ha : Regular A 2 x)
    (hk : ∀ᶠ z in 𝓝 x, K A z = 0) (hl : L A x = 0) :
    sch A x = Coord.schouten (toMetric A) x ∧ wCurv A x = Coord.weyl (toMetric A) x := by
  have hp := (ha.zCurv_zero_iff hk).mp ((ha.of_le (by decide)).zCurv_zero hl)
  exact ⟨hp, by rw [ha.wCurv_form hk, hp]; rfl⟩

lemma Y_F_e_cotton [CurvatureAPI]
    (ha : Regular A 2 x) (hg : Coord.IsMetricAt 3 (toMetric A) x)
    (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (hp : sch A =ᶠ[𝓝 x] Coord.schouten (toMetric A))
    (i j k : Fin 4) :
    pair (Y (A x)) (F A x i j *ᵥ e (A x) k) = -Coord.cotton (toMetric A) x k i j := by
  rw [ha.Y_F_e hk, Coord.nabla_congr .rfl hp, hg.nabla_schouten_symm i,
    hg.nabla_schouten_symm j]
  rfl

lemma normal_of_sch [CurvatureAPI] [BianchiAPI]
    (ha : Regular A 2 x) (hg : Coord.IsMetricAt 3 (toMetric A) x)
    (hk : ∀ᶠ z in 𝓝 x, K A z = 0)
    (hp : sch A =ᶠ[𝓝 x] Coord.schouten (toMetric A)) :
    Normal A x := by
  have hz := (ha.zCurv_zero_iff hk).mpr hp.eq_of_nhds
  refine ⟨hk.self_of_nhds, (ha.of_le (by decide)).L_zero hk.self_of_nhds hz fun j => ?_⟩
  simp only [L, pair_sum_right, pair_smul_right, ha.Y_F_e_cotton hg hk hp, mul_neg,
    Finset.sum_neg_distrib, neg_eq_zero]
  exact hg.trace_cotton j

lemma normal_unique' {B : Conn}
    (ha : Regular A 2 x) (hb : Regular B 2 x)
    (hn : ∀ᶠ z in 𝓝 x, Normal A z) (hn' : ∀ᶠ z in 𝓝 x, Normal B z)
    (he : ∀ᶠ z in 𝓝 x, e (A z) = e (B z)) :
    A x = B x := by
  have ma : toMetric A =ᶠ[𝓝 x] toMetric B :=
    he.mono fun _ h => congrArg gram h
  have hc := (ha.curvature_nf (hn.mono fun _ h => h.k) hn.self_of_nhds.l).1
  have hc' := (hb.curvature_nf (hn'.mono fun _ h => h.k) hn'.self_of_nhds.l).1
  have ee := he.self_of_nhds
  funext i
  refine ha.good.basis.skew_ext (ha.good.sk i) (hb.good.sk i) (congrFun ee i) fun j => ?_
  have ed : diffE A x i j = diffE B x i j := by
    rw [(ha.of_le (by decide)).diffE_of_K hn.self_of_nhds.k,
      (hb.of_le (by decide)).diffE_of_K hn'.self_of_nhds.k,
      hc, hc', Coord.schouten_congr ma, Coord.christ_congr ma, ma.eq_of_nhds, Y, Y, ee]
  have eed : (fun z => e (A z) j) =ᶠ[𝓝 x] fun z => e (B z) j :=
    he.mono fun _ h => congrFun h j
  simp only [diffE, D, ← eed.pd_eq, ← ee, add_right_inj] at ed
  exact ed

end Regular

/-! ## Construction -/

variable {g m p g' m' p' : V 4 → Mat 4 4} {u u' : V 4 → ℝ} {k : ℕ∞ω}

lemma build_congr (hg : g =ᶠ[𝓝 x] g') (hm : m =ᶠ[𝓝 x] m') (hp : p x = p' x) :
    build g m p x = build g' m' p' x := by
  simp only [build, hg.eq_of_nhds, hm.eq_of_nhds, hp, Coord.christ_congr hg, hm.pd_eq]

lemma gradUp_congr (hg : g =ᶠ[𝓝 x] g') (hu : u =ᶠ[𝓝 x] u') :
    Coord.gradUp g u x = Coord.gradUp g' u' x := by
  simp only [Coord.gradUp, hg.eq_of_nhds, hu.pd_eq]

lemma hessian_congr (hg : g =ᶠ[𝓝 x] g') (hu : u =ᶠ[𝓝 x] u') :
    Coord.hessian g u x = Coord.hessian g' u' x := by
  simp only [Coord.hessian, Coord.christ_congr hg, hu.pd_eq, (hu.pd _).pd_eq]

lemma buildI_congr (hg : g =ᶠ[𝓝 x] g') (hm : m x = m' x) (hp : p x = p' x)
    (hu : u =ᶠ[𝓝 x] u') :
    buildI g m p u x = buildI g' m' p' u' x := by
  simp only [buildI, hg.eq_of_nhds, hm, hp, hu.eq_of_nhds,
    gradUp_congr hg hu, hessian_congr hg hu]

lemma pd_frameMid (hm : DifferentiableAt ℝ m x) (i j : Fin 4) :
    pd i (fun z => frameMid (m z) j) x = frameMid (pd i m x) j := by
  let f : Mat 4 4 →ₗ[ℝ] V 6 :=
    ⟨⟨fun n => frameMid n j, fun _ _ => ofMiddle_add ..⟩, fun _ _ => ofMiddle_smul ..⟩
  exact pd_clm_comp f.toContinuousLinearMap hm

namespace Framed

section
variable (hg : Framed g m 1 x) (p : V 4 → Mat 4 4)
include hg

lemma mid_pair (i j : Fin 4) : pair (frameMid (m x) i) (frameMid (m x) j) = g x i j := by
  rw [← gram_apply, gram_frameMid, hg.pull.self_of_nhds]

lemma pd_mid (i j l : Fin 4) :
    pd i g x j l =
      pair (frameMid (m x) l) (frameMid (pd i m x) j) +
      pair (frameMid (m x) j) (frameMid (pd i m x) l) := by
  have h : (fun z => g z j l) =ᶠ[𝓝 x] fun z => pair (frameMid (m z) j) (frameMid (m z) l) :=
    (hg.eventually (by decide)).mono fun _ hz => (hz.mid_pair j l).symm
  have d k := (contDiffAt_pi.mp (cd_frameMid hg.cd) k).differentiableAt one_ne_zero
  have dm := hg.cd.differentiableAt one_ne_zero
  rw [← pd_matrix_elem (hg.isMetricAt.contDiffAt.differentiableAt one_ne_zero), h.pd_eq,
    pd_pair (d j) (d l), pd_frameMid dm, pd_frameMid dm, pair_comm]

lemma build_X (i : Fin 4) : build g m p x i *ᵥ X = frameMid (m x) i :=
  congrFun (hg.build_e p) i

lemma build_Y₀ (i : Fin 4) :
    build g m p x i *ᵥ Y₀ = evalOne (frameMid (m x)) ((g x)⁻¹ *ᵥ p x i) :=
  (basis_frameMid hg.det).byBasis_y ..

lemma build_mid (i j : Fin 4) :
    build g m p x i *ᵥ frameMid (m x) j =
      evalOne (frameMid (m x)) (fun k => Coord.christ g x k i j) -
        g x i j • Y₀ - p x i j • X - frameMid (pd i m x) j :=
  (basis_frameMid hg.det).byBasis_frame ..

lemma good_build [CurvatureAPI] : Good (build g m p x) := by
  rw [good_iff, hg.build_coframe]
  refine ⟨fun i => ?_, hg.det⟩
  have b := basis_frameMid hg.det
  apply b.skew_of_pair
  · rw [hg.build_X, b.orth]
  · rw [hg.build_Y₀, b.swap.eval]
  · rw [hg.build_Y₀, hg.build_X, b.eval, b.orth_y, neg_zero]
  · intro j
    simp only [hg.build_mid, hg.build_X, pair_sub_right, b.eval, pair_smul_right, b.unit,
      mul_one, b.null, mul_zero, hg.mid_pair]
    rw [pair_X_left]
    rw [hg.isMetricAt.isSymm.apply j i]
    simp [frameMid]
  · intro j
    rw [hg.build_Y₀, pair_evalOne_right, gram_frameMid, hg.pull.self_of_nhds, mulVec_mulVec,
      mul_nonsing_inv _ hg.isMetricAt.isUnit_det, one_mulVec]
    simp only [hg.build_mid, pair_sub_right, b.swap.eval, pair_smul_right, b.unit',
      b.null_y]
    simp [pair_Y₀_left, frameMid]
  · intro j k
    have hz : Coord.nabla g g x i j k = 0 := by rw [hg.isMetricAt.nabla_metric]; rfl
    simp only [hg.build_mid, pair_sub_right, evalOne, pair_smul_right, pair_sum_right,
      b.orth_y', b.orth', hg.mid_pair]
    apply eq_neg_of_add_eq_zero_right
    conv_rhs => rw [← neg_zero, ← hz, Coord.nabla, hg.pd_mid]
    tensor_ring! [hg.isMetricAt.isSymm.apply]

lemma diffE_build (i j : Fin 4) :
    diffE (build g m p) x i j =
      evalOne (frameMid (m x)) (fun k => Coord.christ g x k i j) -
        g x i j • Y₀ - p x i j • X := by
  have he : (fun z => e (build g m p z) j) =ᶠ[𝓝 x] fun z => frameMid (m z) j :=
    (hg.eventually (by decide)).mono fun _ hz => congrFun (hz.build_e p) j
  rw [diffE, D_congr rfl he, D, hg.build_mid, pd_frameMid (hg.cd.differentiableAt one_ne_zero)]
  abel

lemma sch_build : sch (build g m p) x = p x := by
  have b := basis_frameMid hg.det
  ext
  simp only [sch_apply, hg.diffE_build, hg.build_Y, pair_sub_right, b.swap.eval, pair_smul_right,
    b.null_y, b.unit']
  ring

lemma metric_build_germ : toMetric (build g m p) =ᶠ[𝓝 x] g :=
  (hg.eventually (by decide)).mono fun _ hz => hz.build_metric p

end

lemma build_reg [CurvatureAPI] (hg : Framed g m (k+1) x) (hp : ContDiffAt ℝ k p x) :
    Regular (build g m p) k x := by
  have h := hg.isMetricAt
  refine ⟨cd_buildSlot (h.contDiffAt.of_le le_self_add) h.det_ne
    (hg.cd.of_le le_self_add) hg.det hp (h.christ_contDiffAt le_rfl)
    (contDiffAt_pi.mpr fun i => hg.cd.pd i le_rfl), ?_⟩
  exact ((hg.of_le le_add_self).eventually (by decide)).mono fun _ hz => hz.good_build p

lemma K_build [CurvatureAPI] (hg : Framed g m 2 x) (hp : ContDiffAt ℝ 1 p x)
    (hs : (p x).IsSymm) :
    K (build g m p) x = 0 := by
  have h : Framed g m 1 x := hg.of_le (by decide)
  funext i j
  rw [(hg.build_reg hp).K_eq, h.diffE_build, h.diffE_build, hs.apply i j,
    h.isMetricAt.isSymm.apply i j]
  simp_rw [h.isMetricAt.christ_symm _ i j]
  simp

private lemma plus_two (k : ℕ∞ω) : k + 1 ≤ k + 2 :=
  add_le_add_right (by decide : (1:ℕ∞ω) ≤ 2) _

lemma canon_reg [CurvatureAPI] (hg : Framed g m (k+2) x) :
    Regular (canon g m) k x :=
  (hg.of_le (plus_two k)).build_reg (hg.isMetricAt.schouten_contDiffAt le_rfl)

lemma buildI_reg (hg : Framed g m (k+1) x) (hp : ContDiffAt ℝ k p x)
    (hu : ContDiffAt ℝ (k+2) u x) :
    ContDiffAt ℝ k (buildI g m p u) x := by
  have h := hg.isMetricAt
  have h₀ := h.of_le le_self_add
  exact cd_buildISlot h₀.contDiffAt h.det_ne (hg.cd.of_le le_self_add) hp
    (hu.of_le le_self_add) (h₀.gradUp_contDiffAt (hu.of_le (plus_two k)))
    (h.hessian_contDiffAt hu)

lemma canonI_reg (hg : Framed g m (k+2) x) (hu : ContDiffAt ℝ (k+2) u x) :
    ContDiffAt ℝ k (canonI g m u) x :=
  (hg.of_le (plus_two k)).buildI_reg (hg.isMetricAt.schouten_contDiffAt le_rfl) hu

lemma canon_K [CurvatureAPI] (hg : Framed g m 3 x) :
    K (canon g m) x = 0 :=
  (hg.of_le (by decide)).K_build (hg.isMetricAt.schouten_contDiffAt le_rfl)
    (hg.isMetricAt.of_le (by decide)).isSymm_schouten

lemma canon_normal [CurvatureAPI] [BianchiAPI] (hg : Framed g m 4 x) :
    Normal (canon g m) x := by
  have h : Framed g m 1 x := hg.of_le (by decide)
  have he : toMetric (canon g m) =ᶠ[𝓝 x] g := h.metric_build_germ _
  apply (hg.canon_reg (k := 2)).normal_of_sch
  · exact (hg.isMetricAt.of_le (by decide)).congr he
  · exact (hg.eventually (by decide)).mono fun _ hz => (hz.of_le (by decide)).canon_K
  · filter_upwards [h.eventually (by decide), he.eventuallyEq_nhds] with z hz ez
    rw [Coord.schouten_congr ez]
    exact hz.sch_build _

lemma canon_curvature [CurvatureAPI] (hg : Framed g m 4 x) :
    sch (canon g m) x = Coord.schouten g x ∧ wCurv (canon g m) x = Coord.weyl g x := by
  have h : Framed g m 1 x := hg.of_le (by decide)
  have hp : sch (canon g m) x = Coord.schouten g x := h.sch_build _
  have hk := (hg.eventually (by decide)).mono fun _ hz => (hz.of_le (by decide)).canon_K
  have he : toMetric (canon g m) =ᶠ[𝓝 x] g := h.metric_build_germ _
  refine ⟨hp, ?_⟩
  rw [(hg.canon_reg (k := 2)).wCurv_form hk, hp, Coord.riemann_congr he, he.eq_of_nhds]
  rfl

end Framed

/-! ## Scale tractor characterization -/

variable {I J : V 4 → V 6}

def dym (A : Conn) (I : V 4 → V 6) (x : V 4) : Mat 4 4 :=
  Matrix.of fun i j => pair (e (A x) j) (D A I x i)

/-- Top component of parallel equation. -/
def TopEq (A : Conn) (I : V 4 → V 6) (x : V 4) : Prop :=
  ∀ i, pair X (D A I x i) = 0

/-- The trace-free normalization specifying the scale tractor without
assuming parallelism. -/
structure WeakScale (A : Conn) (I : V 4 → V 6) (x : V 4) : Prop where
  top : TopEq A I x
  trace : metricTrace (toMetric A x) (dym A I x) = 0

lemma dym_zero (hp : D A I x = 0) : dym A I x = 0 := by
  ext; simp only [dym, of_apply, hp, Pi.zero_apply, pair_zero_right, Matrix.zero_apply]

lemma WeakScale.of_parallel (hp : D A I x = 0) : WeakScale A I x where
  top _ := by rw [hp, Pi.zero_apply, pair_zero_right]
  trace := by simp [dym_zero hp, metricTrace]

lemma topEq_iff (ha : Good (A x)) (hi : DifferentiableAt ℝ I x) :
    TopEq A I x ↔ ∀ i, pd i (omegaOf I) x = pair (e (A x) i) (I x) := by
  simp only [TopEq, pair_X_left, ← pd_omegaOf_sub ha.sk hi, pair_comm (I x), sub_eq_zero]

namespace Regular
section
variable (ha : Regular A 1 x) (hk : K A x = 0)
include ha hk

lemma dym_eq (hi : ContDiffAt ℝ 1 I x) (ht : ∀ᶠ z in 𝓝 x, TopEq A I z) :
    dym A I x =
      Coord.hessian (toMetric A) (omegaOf I) x + omegaOf I x • sch A x +
        pair (Y (A x)) (I x) • toMetric A x := by
  have he j : pd j (omegaOf I) =ᶠ[𝓝 x] fun z => pair (e (A z) j) (I z) := by
    filter_upwards [ha.eventually_good, hi.eventually (by decide), ht] with z az iz tz
    exact (topEq_iff az (iz.differentiableAt one_ne_zero)).mp tz j
  ext i j
  have hh := pd_pair_D (ha.good.sk i) (ha.diff_frame j) (hi.differentiableAt one_ne_zero)
  change _ = pair (diffE A x i j) (I x) + dym A I x i j at hh
  rw [ha.diffE_of_K hk] at hh
  simp only [Matrix.add_apply, Matrix.smul_apply, Coord.hessian_apply,
    (he _).pd_eq, (he _).eq_of_nhds, hh, evalOne, pair_sub_left, pair_smul_left, pair_sum_left]
  rw [pair_X_left, omegaOf]
  simp only [smul_eq_mul]
  ring

lemma hessian_eq (hi : ContDiffAt ℝ 1 I x) (hp : ∀ᶠ z in 𝓝 x, D A I z = 0) :
    Coord.hessian (toMetric A) (omegaOf I) x =
      -(pair (I x) (Y (A x)) • toMetric A x + omegaOf I x • sch A x) := by
  rw [add_comm, pair_comm]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_assoc, ← ha.dym_eq hk hi (hp.mono fun _ h => (WeakScale.of_parallel h).top),
    dym_zero hp.self_of_nhds]

lemma weakScale_iff (hi : ContDiffAt ℝ 1 I x) (ht : ∀ᶠ z in 𝓝 x, TopEq A I z) :
    WeakScale A I x ↔ pair (Y (A x)) (I x) =
      -metricTrace (toMetric A x) (Coord.hessian (toMetric A) (omegaOf I) x +
        omegaOf I x • sch A x) / 4 := by
  have e : WeakScale A I x ↔ metricTrace (toMetric A x) (dym A I x) = 0 :=
    ⟨WeakScale.trace, fun h => ⟨ht.self_of_nhds, h⟩⟩
  rw [e, ha.dym_eq hk hi ht, metricTrace_add, metricTrace_smul_right,
    metricTrace_self ha.met.isSymm ha.met.det_ne]
  constructor
  · intro h; linear_combination h / 4
  · intro h; linear_combination 4 * h

lemma weakScale_unique (hi : ContDiffAt ℝ 1 I x) (hj : ContDiffAt ℝ 1 J x)
    (hi' : ∀ᶠ z in 𝓝 x, WeakScale A I z) (hj' : ∀ᶠ z in 𝓝 x, WeakScale A J z)
    (ho : omegaOf I =ᶠ[𝓝 x] omegaOf J) :
    I x = J x := by
  have si := hi'.self_of_nhds
  have sj := hj'.self_of_nhds
  apply ha.good.basis.ext_pair
  · rw [pair_X_left, pair_X_left]; exact ho.eq_of_nhds
  · rw [(ha.weakScale_iff hk hi (hi'.mono fun _ h => h.top)).mp si,
      (ha.weakScale_iff hk hj (hj'.mono fun _ h => h.top)).mp sj,
      hessian_congr .rfl ho, ho.eq_of_nhds]
  · intro i
    rw [← (topEq_iff ha.good (hi.differentiableAt one_ne_zero)).mp si.top,
      ← (topEq_iff ha.good (hj.differentiableAt one_ne_zero)).mp sj.top, ho.pd_eq]

end
end Regular

namespace Framed

lemma topEq_build [CurvatureAPI] (hg : Framed g m 2 x) (hp : ContDiffAt ℝ 1 p x)
    (hu : ContDiffAt ℝ 3 u x) :
    TopEq (build g m p) (buildI g m p u) x := by
  rw [topEq_iff (hg.build_reg hp).good ((hg.buildI_reg hp hu).differentiableAt one_ne_zero),
    omegaOf_buildI, hg.build_e]
  intro i
  have b := basis_frameMid hg.det
  rw [buildI, buildISlot, pair_add_right, pair_add_right, pair_smul_right, pair_smul_right,
    b.orth_y', b.orth', mul_zero, mul_zero, zero_add, zero_add,
    pair_evalOne_right, gram_frameMid, hg.pull.self_of_nhds, Coord.gradUp, mulVec_mulVec,
    mul_nonsing_inv _ hg.isMetricAt.isUnit_det, one_mulVec]

lemma weakScale_build [CurvatureAPI] (hg : Framed g m 2 x) (hp : ContDiffAt ℝ 1 p x)
    (hs : (p x).IsSymm) (hu : ContDiffAt ℝ 3 u x) :
    WeakScale (build g m p) (buildI g m p u) x := by
  have h : Framed g m 1 x := hg.of_le (by decide)
  have b := basis_frameMid hg.det
  have ht : ∀ᶠ z in 𝓝 x, TopEq (build g m p) (buildI g m p u) z := by
    filter_upwards [hg.eventually (by decide), hp.eventually (by decide),
      hu.eventually (by decide)] with z gz pz uz
    exact gz.topEq_build pz uz
  rw [(hg.build_reg hp).weakScale_iff (hg.K_build hp hs) (hg.buildI_reg hp hu) ht,
    omegaOf_buildI, hessian_congr (h.metric_build_germ p) .rfl, (h.metric_build_germ p).eq_of_nhds,
    h.sch_build, hg.build_Y, buildI, buildISlot, pair_add_right, pair_add_right,
    b.swap.eval, pair_smul_right, pair_smul_right, b.null_y, b.unit', mul_zero, mul_one,
    add_zero, zero_add]

lemma weakScale_canon [CurvatureAPI] (hg : Framed g m 3 x) (hu : ContDiffAt ℝ 3 u x) :
    WeakScale (canon g m) (canonI g m u) x :=
  (hg.of_le (by decide)).weakScale_build (hg.isMetricAt.schouten_contDiffAt le_rfl)
    (hg.isMetricAt.of_le (by decide)).isSymm_schouten hu

end Framed

lemma WeakScale.congr {B : Conn} (hw : WeakScale A I x) (he : B x = A x) :
    WeakScale B I x := by
  have hd : D B I x = D A I x := D_congr he .rfl
  constructor
  · intro i; rw [hd]; exact hw.top i
  · unfold dym toMetric; rw [he, hd]; exact hw.trace

/-! ## Gauge covariance -/

section
variable {H : V 4 → Mat 6 6}

lemma diff_changeGauge (ha : DifferentiableAt ℝ A x)
    (hh : ContDiffAt ℝ 2 H x) (hd : (H x).det ≠ 0) :
    DifferentiableAt ℝ (changeGauge A H) x := by
  have dh := hh.differentiableAt (by decide)
  refine differentiableAt_pi.mpr fun i =>
    ((dh.matrix_mul (differentiableAt_pi.mp ha i)).sub ?_).matrix_mul (dh.matrix_inv hd)
  exact (hh.pd i (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt one_ne_zero

lemma changeGauge_F (ha : DifferentiableAt ℝ A x)
    (hh : ContDiffAt ℝ 2 H x) (hd : (H x).det ≠ 0) (i j : Fin 4) :
    F (changeGauge A H) x i j = H x * F A x i j * (H x)⁻¹ := by
  suffices h : F (changeGauge A H) x i j * H x = H x * F A x i j by
    rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one]
  apply Matrix.ext_of_mulVec_single
  intro v
  let w : V 4 → V 6 := fun _ => Pi.single v 1
  change _ *ᵥ w x = _ *ᵥ w x
  have dw : ContDiffAt ℝ 2 w x := contDiffAt_const
  have eq k : (fun z => D (changeGauge A H) (fun y => H y *ᵥ w y) z k) =ᶠ[𝓝 x]
      fun z => H z *ᵥ D A w z k := by
    filter_upwards [hh.eventually (by decide), hh.continuousAt.matrix_det.eventually_ne hd]
      with z hz dz
    exact D_changeGauge dz (hz.differentiableAt (by decide)) (differentiableAt_const _) _
  have dh := hh.differentiableAt (by decide)
  have d k : DifferentiableAt ℝ (fun z => D A w z k) x := by
    simp only [w, D_const]
    exact (differentiableAt_pi.mp ha k).matrix_mulVec (differentiableAt_const _)
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    ← D_comm (diff_changeGauge ha hh hd) (hh.matrix_mulVec dw),
    D_congr rfl (eq j), D_congr rfl (eq i),
    D_changeGauge hd dh (d j), D_changeGauge hd dh (d i),
    ← mulVec_sub, D_comm ha dw]

lemma inverse_of_scale {m n : Mat 4 4} {f : ℝ}
    (h : n = f ^ 2 • m) (hne : f ≠ 0) :
    f ^ 2 • n⁻¹ = m⁻¹ := by
  rw [h, Coord.inv_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hne), one_smul]

lemma metricTrace_scale {m n : Mat 4 4} {f : ℝ}
    (h : n = f ^ 2 • m) (hne : f ≠ 0) (p : Mat 4 4) :
    f ^ 2 * metricTrace n p = metricTrace m p := by
  simp only [metricTrace, ← inverse_of_scale h hne, Finset.mul_sum, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

namespace Regular

variable (ha : Regular A 1 x)
    (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
include ha hh hg

lemma changeGauge_K (i j : Fin 4) :
    K (Cartan.changeGauge A H) x i j = H x *ᵥ (factor (H x) • K A x i j) := by
  have g := hg.self_of_nhds
  rw [K, K, changeGauge_F ha.diff hh g.det_ne, ← mulVec_mulVec, g.inv_map_X, ← mulVec_mulVec,
    mulVec_smul]

variable (hk : K A x = 0)
include hk

lemma changeGauge_k : K (Cartan.changeGauge A H) x = 0 := by
  funext i j
  simp [ha.changeGauge_K hh hg, hk]

lemma changeGauge_Fe (i j k : Fin 4) :
    F (Cartan.changeGauge A H) x i j *ᵥ e (Cartan.changeGauge A H x) k =
      H x *ᵥ (factor (H x) • (F A x i j *ᵥ e (A x) k)) := by
  have hz : F A x i j *ᵥ X = 0 := show K A x i j = 0 by rw [hk]; rfl
  have g := hg.self_of_nhds
  rw [changeGauge_F ha.diff hh g.det_ne, e_changeGauge (hh.differentiableAt (by decide)) hg,
    mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.det_ne),
    mul_one, ← mulVec_mulVec, mulVec_add, mulVec_smul, mulVec_smul, hz, smul_zero, add_zero]

lemma changeGauge_L (j : Fin 4) :
    factor (H x) ^ 2 • L (Cartan.changeGauge A H) x j =
      H x *ᵥ (factor (H x) • L A x j) := by
  have hm := metric_changeGauge ha.good.sk (hh.differentiableAt (by decide)) hg
  rw [L, L, ← inverse_of_scale hm hg.self_of_nhds.factor_ne]
  simp only [Finset.smul_sum, ha.changeGauge_Fe hh hg hk, Matrix.smul_apply, smul_eq_mul,
    mulVec_sum, mulVec_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ring

lemma changeGauge_wCurv :
    wCurv (Cartan.changeGauge A H) x = factor (H x) ^ 2 • wCurv A x := by
  funext l k i j
  have hz : pair X (F A x i j *ᵥ e (A x) k) = 0 := by
    rw [(ha.skew_F i j).pair_right]
    change -pair (K A x i j) _ = _
    simp [hk, pair_zero_left]
  simp only [wCurv, Pi.smul_apply, smul_eq_mul]
  rw [ha.changeGauge_Fe hh hg hk, e_changeGauge (hh.differentiableAt (by decide)) hg,
    hg.self_of_nhds.ortho.pair_map, pair_smul_right, pair_add_left, pair_smul_left,
    pair_smul_left, hz]
  ring

lemma changeGauge_zCurv : zCurv (Cartan.changeGauge A H) x = zCurv A x := by
  have hm := metric_changeGauge ha.good.sk (hh.differentiableAt (by decide)) hg
  ext k j
  simp only [zCurv, of_apply, ha.changeGauge_wCurv hh hg hk, Pi.smul_apply, toMetric]
  rw [← inverse_of_scale hm hg.self_of_nhds.factor_ne]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit hk in
lemma changeGauge_normal (hn : Normal A x) : Normal (Cartan.changeGauge A H) x := by
  refine ⟨ha.changeGauge_k hh hg hn.k, ?_⟩
  funext j
  apply smul_right_injective _ (pow_ne_zero 2 hg.self_of_nhds.factor_ne)
  simp [ha.changeGauge_L hh hg hn.k, hn.l]

end Regular

lemma WeakScale.gauge (hw : WeakScale A I x)
    (hs : ∀ i, skew (A x i)) (hi : DifferentiableAt ℝ I x)
    (hh : DifferentiableAt ℝ H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    WeakScale (changeGauge A H) (fun z => H z *ᵥ I z) x := by
  have g := hg.self_of_nhds
  have hm : toMetric (changeGauge A H) x = factor (H x) ^ 2 • toMetric A x :=
    metric_changeGauge hs hh hg
  constructor
  · intro i
    rw [D_changeGauge g.det_ne hh hi, ← g.map_smul_X, g.ortho.pair_map,
      pair_smul_left, hw.top, mul_zero]
  · have he : dym (changeGauge A H) (fun z => H z *ᵥ I z) x = factor (H x) • dym A I x := by
      ext
      simp only [dym, of_apply, D_changeGauge g.det_ne hh hi, e_changeGauge hh hg,
        g.ortho.pair_map, pair_add_left, pair_smul_left, hw.top _,
        mul_zero, add_zero, Matrix.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (pow_ne_zero 2 g.factor_ne)
    rw [he, metricTrace_scale hm g.factor_ne, metricTrace_smul_right, hw.trace, mul_zero, mul_zero]

end

lemma WeakScale.scale (hw : WeakScale A I x) (hi : DifferentiableAt ℝ I x) (c : ℝ) :
    WeakScale A (fun z => c • I z) x := by
  have hd i : D A (fun z => c • I z) x i = c • D A I x i := by
    rw [D_smul (differentiableAt_const c) hi, pd_const, zero_smul, zero_add]
  constructor
  · intro i
    rw [hd, pair_smul_right, hw.top, mul_zero]
  · have he : dym A (fun z => c • I z) x = c • dym A I x := by
      ext
      simp only [dym, of_apply, hd, pair_smul_right, Matrix.smul_apply, smul_eq_mul]
    rw [he, metricTrace_smul_right, hw.trace, mul_zero]

/-! ## Coordinate covariance -/

variable {y : V 4 → V 4}

lemma d_jacmat (hy : ContDiffAt ℝ 2 y x) :
    DifferentiableAt ℝ (jacmat y) x :=
  (hy.jacmat (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt one_ne_zero

lemma pd_jacmat (hy : ContDiffAt ℝ 2 y x) (i k j : Fin 4) :
    pd i (jacmat y) x k j = pd i (pd j y) x k := by
  rw [← pd_matrix_elem (d_jacmat hy)]
  exact pd_apply ((hy.pd j (show (1:ℕ∞ω)+1 ≤ 2 by decide)).differentiableAt one_ne_zero) _

lemma pd_jacmat_symm (hy : ContDiffAt ℝ 2 y x) (i k j : Fin 4) :
    pd i (jacmat y) x k j = pd j (jacmat y) x k i := by
  rw [pd_jacmat hy, pd_jacmat hy, pd_comm hy]

lemma pd_onePull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → Fin 4 → E}
    (hu : DifferentiableAt ℝ u (y x)) (hy : ContDiffAt ℝ 2 y x) (i j : Fin 4) :
    pd i (fun z j => ∑ k, jacmat y z k j • u (y z) k) x j =
      ∑ k, (pd i (jacmat y) x k j • u (y x) k + jacmat y x k j •
        ∑ l, jacmat y x l i • pd l u (y x) k) := by
  have dy := hy.differentiableAt (by decide)
  have dc k := (differentiableAt_pi.mp hu k)
  have de k : DifferentiableAt ℝ (fun z => u (y z) k) x := (dc k).comp x dy
  have ds j k := ((d_jacmat hy).matrix_elem k j).fun_smul (de k)
  have db := differentiableAt_pi.mpr fun j => DifferentiableAt.fun_sum
    (u := Finset.univ) fun k _ => ds j k
  rw [← pd_apply db, pd_fun_sum (fun k _ => ds j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_fun_smul ((d_jacmat hy).matrix_elem k j) (de k), pd_matrix_elem (d_jacmat hy),
    pd_fun_comp (dc k) dy]
  simp only [fderiv_apply_eq_sum_pd, pd_apply hu, jacmat_apply]

lemma pullback_F (ha : DifferentiableAt ℝ A (y x)) (hy : ContDiffAt ℝ 2 y x)
    (i j : Fin 4) :
    F (pullback A y) x i j =
      ∑ k, ∑ l, (jacmat y x k i * jacmat y x l j) • F A (y x) k l := by
  unfold F pullback
  ext
  simp only [pd_onePull ha hy, Matrix.sub_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply]
  tensor_ring! [pd_jacmat_symm hy]

lemma inv_pull_trace {g m : Mat 4 4} (hm : m.det ≠ 0) (i k : Fin 4) :
    ∑ a, ∑ b, m i a * (pull g m)⁻¹ a b * m k b = g⁻¹ i k := by
  have he : m * ((pull g m)⁻¹ * mᵀ) = g⁻¹ := by
    rw [pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul, mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), one_mul]
    rwa [det_transpose, isUnit_iff_ne_zero]
  rw [← he]
  simp only [Matrix.mul_apply, transpose_apply]
  tensor_ring!

lemma pullback_L (ha : DifferentiableAt ℝ A (y x)) (hy : ContDiffAt ℝ 2 y x)
    (hd : (jacmat y x).det ≠ 0) (j : Fin 4) :
    L (pullback A y) x j = ∑ l, jacmat y x l j • L A (y x) l := by
  funext w
  simp only [L, metric_pullback, pullback_F ha hy, e_pullback, framePull, evalOne,
    Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    col_apply]
  tensor_ring! [inv_pull_trace (g := metric (A (y x))) hd]

lemma pullback_normal (ha : Regular A 1 (y x)) (hy : ContDiffAt ℝ 2 y x)
    (hd : (jacmat y x).det ≠ 0) (hn : Normal A (y x)) :
    Normal (pullback A y) x := by
  constructor
  · funext i j
    have hz (k l) : F A (y x) k l *ᵥ X = 0 := show K A (y x) k l = 0 by rw [hn.k]; rfl
    simp [K, pullback_F ha.diff hy, sum_mulVec, smul_mulVec, hz]
  · funext j
    simp [pullback_L ha.diff hy hd, hn.l]

lemma WeakScale.coordinate (hw : WeakScale A I (y x))
    (hi : DifferentiableAt ℝ I (y x)) (hy : DifferentiableAt ℝ y x)
    (hd : (jacmat y x).det ≠ 0) :
    WeakScale (pullback A y) (I ∘ y) x := by
  constructor
  · intro i
    simp only [D_pullback hy hi, evalOne, pair_sum_right, pair_smul_right, hw.top _,
      mul_zero, Finset.sum_const_zero]
  · rw [← hw.trace]
    simp only [metricTrace, toMetric, metric_pullback, dym, of_apply, D_pullback hy hi, e_pullback,
      framePull, evalOne, pair_sum_left, pair_sum_right, pair_smul_left, pair_smul_right, col_apply]
    tensor_ring! [inv_pull_trace (g := metric (A (y x))) hd]

lemma Framed.pullback {g m : V 4 → Mat 4 4} {k : ℕ∞ω}
    {y : V 4 → V 4} {x : V 4}
    (hf : Framed g m k (y x))
    (hy : ContDiffAt ℝ (k+1) y x) (hj : (jacmat y x).det ≠ 0) :
    Framed (Coord.pullback y g) (fun z => m (y z) * jacmat y z) k x := by
  refine ⟨(hf.cd.comp x (hy.of_le le_self_add)).matrix_mul (hy.jacmat le_rfl), ?_, ?_⟩
  · rw [det_mul]; exact mul_ne_zero hf.det hj
  · filter_upwards [hy.continuousAt.eventually hf.pull] with z hz
    rw [pull_mul, hz]; rfl

/-! ## Naturality -/

lemma frameMid_mul (a b : Mat 4 4) :
    frameMid (a * b) = framePull (frameMid a) b := by
  funext j
  unfold framePull evalOne frameMid
  apply slots_ext
  · simp [Finset.sum_apply]
  · simp [Finset.sum_apply]
  · simp only [middle_ofMiddle, middle_sum, middle_smul]
    funext i
    simp only [col_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    tensor_ring!

lemma IsGauge.mid_ofMid {H : Mat 6 6} (hh : IsGauge H)
    (h₀ : H *ᵥ Y₀ = factor H • Y₀) (v : V 4) :
    H *ᵥ ofMiddle v = ofMiddle (quotientMap H *ᵥ v) := by
  apply slots_ext
  · rw [hh.top, ofMiddle_zero, ofMiddle_zero, mul_zero]
  · have h := hh.ortho.pair_map Y₀ (ofMiddle v)
    rw [h₀, pair_smul_left, pair_Y₀_left, pair_Y₀_left, ofMiddle_one] at h
    rw [ofMiddle_one]
    exact (mul_eq_zero.mp h).resolve_left hh.factor_ne
  · rw [middle_ofMiddle, quotientMap_mulVec]

lemma Framed.rotate (hg : Framed g m k x) {H : Mat 6 6} (hh : IsGauge H) :
    Framed (fun z => factor H ^ 2 • g z)
      (fun z => factor H • (quotientMap H * m z)) k x := by
  refine ⟨contDiffAt_const.fun_smul (contDiffAt_const.matrix_mul hg.cd), ?_, ?_⟩
  · rw [det_smul, det_mul]
    exact mul_ne_zero (pow_ne_zero _ hh.factor_ne) (mul_ne_zero hh.det_quotientMap hg.det)
  · filter_upwards [hg.pull] with z hz
    rw [pull_smul, pull_mul, hh.quotientMap_pull, hz]

section
variable [CurvatureAPI] [BianchiAPI]

lemma canon_unique (hg : Framed g m 4 x) (ha : Regular A 2 x)
    (hn : ∀ᶠ z in 𝓝 x, Normal A z)
    (he : ∀ᶠ z in 𝓝 x, e (A z) = frameMid (m z)) :
    canon g m x = A x := by
  have hf := hg.eventually (by decide)
  apply (hg.canon_reg (k := 2)).normal_unique' ha (hf.mono fun _ h => h.canon_normal) hn
  filter_upwards [hf, he] with z hz ez
  rw [hz.canon_e, ez]

omit [BianchiAPI] in
lemma canonI_unique (hg : Framed g m 3 x) (hu : ContDiffAt ℝ 3 u x)
    (hi : ContDiffAt ℝ 1 I x) (hw : ∀ᶠ z in 𝓝 x, WeakScale (canon g m) I z)
    (ho : omegaOf I =ᶠ[𝓝 x] u) :
    canonI g m u x = I x := by
  refine (hg.canon_reg (k := 1)).weakScale_unique hg.canon_K (hg.canonI_reg hu) hi ?_ hw ?_
  · filter_upwards [hg.eventually (by decide), hu.eventually (by decide)] with z gz uz
    exact gz.weakScale_canon uz
  · rw [omegaOf_canonI]; exact ho.symm

lemma coordinate_canon (hg : Framed g m 4 (y x))
    (hy : ContDiffAt ℝ 5 y x) (hd : (jacmat y x).det ≠ 0) :
    canon (Coord.pullback y g) (fun z => m (y z) * jacmat y z) x = pullback (canon g m) y x := by
  apply canon_unique (hg.pullback hy hd) ((hg.canon_reg (k := 2)).pullback
    (hy.of_le (by decide)) hd)
  · have hj := (hy.jacmat (show (4:ℕ∞ω)+1 ≤ 5 by decide)).continuousAt.matrix_det.eventually_ne hd
    filter_upwards [hy.continuousAt.eventually (hg.eventually (by decide)),
      hy.eventually (by decide), hj] with z gz yz dz
    exact pullback_normal ((gz.canon_reg (k := 2)).of_le (by decide))
      (yz.of_le (by decide)) dz gz.canon_normal
  · filter_upwards [hy.continuousAt.eventually (hg.eventually (by decide))] with z gz
    rw [e_pullback, gz.canon_e, frameMid_mul]

lemma coordinate_canonI (hg : Framed g m 4 (y x))
    (hy : ContDiffAt ℝ 5 y x) (hd : (jacmat y x).det ≠ 0)
    (hu : ContDiffAt ℝ 4 u (y x)) :
    canonI (Coord.pullback y g) (fun z => m (y z) * jacmat y z) (u ∘ y) x =
      canonI g m u (y x) := by
  refine canonI_unique (I := canonI g m u ∘ y) ((hg.pullback hy hd).of_le (by decide))
    ((hu.of_le (by decide)).comp x (hy.of_le (by decide))) ?_ ?_ ?_
  · exact ((hg.canonI_reg (k := 2) hu).of_le (by decide)).comp x (hy.of_le (by decide))
  · have hj := (hy.jacmat (show (4:ℕ∞ω)+1 ≤ 5 by decide)).continuousAt.matrix_det.eventually_ne hd
    filter_upwards [hy.continuousAt.eventually (hg.eventually (by decide)),
      hy.continuousAt.eventually (hu.eventually (by decide)),
      hy.eventually (by decide), hj] with z gz uz yz dz
    have w := (gz.of_le (by decide)).weakScale_canon (uz.of_le (by decide))
    exact (w.coordinate ((gz.canonI_reg (k := 2) uz).differentiableAt (by decide))
      (yz.differentiableAt (by decide)) dz).congr (coordinate_canon gz yz dz)
  · exact Eventually.of_forall fun z => congrFun (omegaOf_canonI g m u) (y z)

lemma rotate_canon (hg : Framed g m 4 x) {H : Mat 6 6}
    (hh : IsGauge H) (h₀ : H *ᵥ Y₀ = factor H • Y₀) :
    canon (fun z => factor H ^ 2 • g z) (fun z => factor H • (quotientMap H * m z)) x =
      changeGauge (canon g m) (fun _ => H) x := by
  apply canon_unique (hg.rotate hh)
    ((hg.canon_reg (k := 2)).changeGauge contDiffAt_const (Eventually.of_forall fun _ => hh))
  · filter_upwards [hg.eventually (by decide)] with z gz
    exact ((gz.canon_reg (k := 2)).of_le (by decide)).changeGauge_normal
      contDiffAt_const (Eventually.of_forall fun _ => hh) gz.canon_normal
  · filter_upwards [hg.eventually (by decide)] with z gz
    funext j
    rw [e_changeGauge (differentiableAt_const H) (Eventually.of_forall fun _ => hh),
      pd_const, zero_smul, add_zero, gz.canon_e, mulVec_smul, frameMid,
      hh.mid_ofMid h₀, ← ofMiddle_smul]
    rfl

lemma rotate_canonI (hg : Framed g m 4 x) (hu : ContDiffAt ℝ 4 u x) {H : Mat 6 6}
    (hh : IsGauge H) (h₀ : H *ᵥ Y₀ = factor H • Y₀) (c : ℝ) :
    canonI (fun z => factor H ^ 2 • g z) (fun z => factor H • (quotientMap H * m z))
      (fun z => c * factor H * u z) x =
      c • (H *ᵥ canonI g m u x) := by
  refine canonI_unique (I := fun z => c • (H *ᵥ canonI g m u z))
    ((hg.rotate hh).of_le (by decide)) (contDiffAt_const.mul (hu.of_le (by decide))) ?_ ?_ ?_
  · exact contDiffAt_const.fun_smul (contDiffAt_const.matrix_mulVec
      ((hg.canonI_reg (k := 2) hu).of_le (by decide)))
  · filter_upwards [hg.eventually (by decide), hu.eventually (by decide)] with z gz uz
    have w := (gz.of_le (by decide)).weakScale_canon (uz.of_le (by decide))
    have d := (gz.canonI_reg (k := 2) uz).differentiableAt (by decide)
    have w' := (w.gauge (gz.canon_reg (k := 2)).good.sk d (differentiableAt_const H)
      (Eventually.of_forall fun _ => hh)).scale ((differentiableAt_const H).matrix_mulVec d) c
    exact w'.congr (rotate_canon gz hh h₀)
  · refine Eventually.of_forall fun z => ?_
    rw [omegaOf, Pi.smul_apply, smul_eq_mul, hh.top, ← mul_assoc]
    change _ * omegaOf (canonI g m u) z = _
    rw [omegaOf_canonI]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan
