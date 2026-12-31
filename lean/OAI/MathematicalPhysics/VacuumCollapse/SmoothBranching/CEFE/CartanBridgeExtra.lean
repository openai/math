module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryCore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Supplements to the metric bridge

A first-order affine formula for Ricci. Parity of the canonical lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open _root_.Matrix
open Cartan

/-! ## Ricci -/

namespace RicReader

abbrev Low := Tcr × Frm TAlg
abbrev High := ℝ × Frm LorAlg × Frm (Frm TAlg)

def conn (U : Frm TAlg) : Fiber := fun i => (U i).mat

def schSlot (u : Low) (y : V 6) (s : High) : Mat 4 4 :=
  let e₀ := e (conn u.2)
  let A := conn (s.1 • u.2 + insertJ₁ u.1 s.2.1)
  Matrix.of fun i j => -pair y (e (conn (s.2.2 i)) j + A i *ᵥ e₀ j)

def ricSlot (b : Low × V 6 × Mat 4 4 × Mat 4 4) (s : High) : Mat 4 4 :=
  let g := b.2.2.1
  let gi := b.2.2.2
  let p := schSlot b.1 b.2.1 s
  (2 : ℝ) • p + (∑ i, ∑ j, gi i j * p i j) • g

def ricSlotCL (b : Low × V 6 × Mat 4 4 × Mat 4 4) : High →L[ℝ] Mat 4 4 :=
  (IsLinearMap.mk' (ricSlot b) (by poly_fam)).toContinuousLinearMap

lemma cd_ricSlotCL (k : ℕ∞ω) : ContDiff ℝ k ricSlotCL := by
  refine contDiff_clm_apply_iff.mpr fun s => ?_
  change ContDiff ℝ k (fun b => ricSlot b s)
  poly_fam

def ric (u : Low) : High →L[ℝ] Mat 4 4 :=
  let a := conn u.2
  ricSlotCL (u, Y a, metric a, (metric a)⁻¹)

lemma cd_ric (k : ℕ∞ω) {u : Low} (hd : (legsMat (legs u.2)).det ≠ 0) :
    ContDiffAt ℝ k ric u := by
  have hc : ContDiffAt ℝ k (fun x : Low => conn x.2) u :=
    contDiffAt_pi.mpr fun i => TAlg.cd_mat (contDiffAt_pi.mp contDiffAt_snd i)
  have hd' : (metric (conn u.2)).det ≠ 0 :=
    (Raw.good_conn (x := (u.1, u.2, 0)) hd).det
  exact (cd_ricSlotCL k).contDiffAt.comp u
    (contDiffAt_id.prodMk ((cd_Y hc hd').prodMk
      ((cd_metric hc).prodMk ((cd_metric hc).matrix_inv hd'))))

variable {u : V 4 → Split} {x : V 4}

lemma frame_raw (u : V 4 → Split) (z : V 4) :
    e (rawConn (raw u) z) = e (conn (u z).U) := by
  funext j
  change ((u z).U j + insertJ (u z).I ((u z).a j)).mat *ᵥ X = _
  rw [TAlg.mat_add, add_mulVec, insertJ_mulVec_X, add_zero]
  rfl

lemma sch_raw (hu : DifferentiableAt ℝ u x) :
    sch (rawConn (raw u)) x =
      schSlot ((u x).I, (u x).U) (Y (conn (u x).U))
        (1, (u x).a, parts (fun z => (u z).U) x) := by
  ext i j
  let L : Frm TAlg →L[ℝ] V 6 :=
    (IsLinearMap.mk' (fun b => e (conn b) j) (by poly_fam)).toContinuousLinearMap
  have he : pd i (fun z => e (conn (u z).U) j) x =
      e (conn (pd i (fun z => (u z).U) x)) j :=
    pd_clm_comp L (show DifferentiableAt ℝ (fun z => (u z).U) x from hu.snd.fst)
  simp only [sch, schSlot, of_apply, Y, D, frame_raw, one_smul, he]
  rfl

lemma read_ric [GeometryAPI] [BridgeAPI] {κ : ℝ}
    (hu : ContDiffAt ℝ 3 u x)
    (he : ∀ᶠ z in 𝓝 x, Exact (raw u) κ z 0) :
    Coord.ricci (cap (raw u)).g x =
      ric ((u x).I, (u x).U) (1, (u x).a, parts (fun z => (u z).U) x) := by
  let A := rawConn (raw u)
  have hr : ContDiffAt ℝ 2 (raw u) x := raw_smooth hu
  have ha : Regular A 2 x := regular_rawConn hr he.self_of_nhds.det
  have hn : ∀ᶠ z in 𝓝 x, Normal A z := by
    filter_upwards [hr.eventually (by decide), he] with z hz ez
    exact (vac_of_exact (hz.differentiableAt (by decide)) ez).normal
  have hp := (normal_to_curvature ha (hn.mono fun _ h => h.k) hn.self_of_nhds.l).1
  have hg : Coord.IsMetricAt 2 (toMetric A) x := ha.isMetricAt
  have hm : toMetric A x = metric (conn (u x).U) := congrArg gram (frame_raw u x)
  rw [← rawConn_metric]
  change Coord.ricci (toMetric A) x = _
  rw [hg.ricci_schouten, ← hp, sch_raw (hu.differentiableAt (by decide)), hm]
  rfl

end RicReader

/-! ## Naturality and parity -/

lemma transform_make [GeometryAPI] [GaugeAPI]
    {c c' : Cap} {m m' : V 4 → Mat 4 4}
    {y : V 4 → V 4} {x : V 4} {h : Mat 6 6}
    (hf : Framed c.g m 4 (y x)) (ho : ContDiffAt ℝ 4 c.Ω (y x))
    (hd : PairSkew (c.d (y x)))
    (hy : ContDiffAt ℝ 5 y x) (hj : (jacmat y x).det ≠ 0)
    (hh : IsGauge h) (hh' : h *ᵥ Y₀ = factor h • Y₀)
    (hg' : c'.g =ᶠ[𝓝 x] fun z => factor h ^ 2 • Coord.pullback y c.g z)
    (ho' : c'.Ω =ᶠ[𝓝 x] fun z => factor h * c.Ω (y z))
    (hm' : m' =ᶠ[𝓝 x] fun z =>
      factor h • (quotientMap h * (m (y z) * jacmat y z)))
    (hd' : c'.d x = factor h • pull4 (c.d (y x)) (jacmat y x)) :
    transform (make c m 0) y (fun _ => h) x = make c' m' 0 x := by
  have ha : (make c m 0 (y x)).conn = canon c.g m (y x) := by
    rw [make_zero]
    exact pack_conn (regular_canon (k := 2) hf).good.sk _ _
  have hi : (make c m 0 (y x)).I.vec = canonI c.g m c.Ω (y x) := by
    rw [make_I, matterP_zero]; rfl
  have hp : pullback (fun z => (make c m 0 z).conn) y x =
      pullback (canon c.g m) y x :=
    pullback_congr (EventuallyEq.refl ..) ha
  have hf' := hf.pullback hy hj
  have hc := canonI_const hf' (ho.comp x (hy.of_le (by decide))) hh hh' 1
  simp only [one_mul, one_smul, Function.comp_apply] at hc
  simp only [transform, changeGauge_const]
  rw [hp, hi, (made_make hf hd 0).divided,
    make_zero, hd', canon_congr hg' hm', canonI_congr hg' hm' ho',
    canon_const hf' hh hh', canon_pullback hf hy hj, hc, canonI_pullback hf hy hj ho]

lemma parityQ_T : parityQᵀ = parityQ := by rw [parityQ, transpose_neg, (isSymm_eta 4).eq]

lemma parityQ_self_mul : parityQ * parityQ = 1 := by simp [parityQ, eta_mul_eta]

lemma parityQ_inv : parityQ⁻¹ = parityQ := inv_eq_left_inv parityQ_self_mul

lemma parityQ_ne : parityQ.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← det_mul, parityQ_self_mul, det_one]; exact one_ne_zero)

lemma parityQ_pull_apply (g : Mat 4 4) (i j : Fin 4) :
    pull g parityQ i j = (if i = 0 then -1 else 1) * g i j * (if j = 0 then -1 else 1) := by
  rw [pull, parityQ_T]
  rw [parityQ, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, eta,
    mul_diagonal, diagonal_mul]
  simp only [Fin.val_eq_zero_iff]

lemma parityQ_sliceCoframe (g : Mat 4 4) :
    sliceCoframe (pull g parityQ) = parityQ * (sliceCoframe g * parityQ) := by
  have hi : (pull g parityQ)⁻¹ = pull g⁻¹ parityQ := by
    simp only [pull, parityQ_T, Matrix.mul_inv_rev, parityQ_inv, Matrix.mul_assoc]
  have hm : sliceMetric (pull g parityQ) = sliceMetric g := by
    ext; simp [sliceMetric_apply, parityQ_pull_apply]
  have hl : sliceLapse (pull g parityQ) = sliceLapse g := by
    simp [sliceLapse, hi, parityQ_pull_apply]
  have hs : sliceShift (pull g parityQ) = -sliceShift g := by
    ext; simp [sliceShift, sp_apply, neg_div, sliceFlow_apply, hi, parityQ_pull_apply]
  rw [← Matrix.mul_assoc]
  conv_rhs => lhs; lhs; rw [← parityQ_T]
  change _ = pull _ _
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [parityQ_pull_apply, sliceCoframe, hm, hl, hs, mulVec_neg]

lemma parityH_Y : parityH *ᵥ Y₀ = factor parityH • Y₀ := by
  simp [parityH, parabolic_mulVec, parabolic_factor, bil]
  funext i; cases i using Fin.cases <;> simp [Y₀, Pi.single_eq_of_ne]

def parityMap : V 4 → V 4 := fun z => parityQ *ᵥ z

lemma cd_parityMap {k : ℕ∞ω} {x : V 4} : ContDiffAt ℝ k parityMap x :=
  contDiffAt_const.matrix_mulVec contDiffAt_id

lemma jacmat_parityMap (x : V 4) : jacmat parityMap x = parityQ := by
  ext i j
  have f := pd_matrix_mulVec (z := x) (d := j) (differentiableAt_const parityQ) differentiableAt_id
  change pd j (fun z => parityQ *ᵥ id z) x i = _
  rw [f, pd_const, zero_mulVec, zero_add, pd_id]
  simp

lemma parityRaw_coord (u : V 4 → Raw) (x : V 4) :
    parityRaw (u (parityMap x)) =
      gaugeRaw (pullRaw u parityMap) (fun _ => parityH) x := by
  have hd : parts (fun _ => parityH) x = 0 := funext fun _ => pd_const _
  rw [gaugeRaw, hd, pullRaw, jacmat_parityMap]; rfl

lemma parity_makeVac_direct [GeometryAPI] [GaugeAPI] [TransformAPI]
    {c c' : Cap} {x : V 4}
    (hg : ContDiffAt ℝ 4 c.g (parityMap x))
    (ho : ContDiffAt ℝ 4 c.Ω (parityMap x))
    (hs : ∀ᶠ z in 𝓝 (parityMap x), Sliced (c.g z))
    (hd : PairSkew (c.d (parityMap x)))
    (hg' : c'.g =ᶠ[𝓝 x] fun z => pull (c.g (parityMap z)) parityQ)
    (ho' : c'.Ω =ᶠ[𝓝 x] fun z => c.Ω (parityMap z))
    (hd' : c'.d x = pull4 (c.d (parityMap x)) parityQ) :
    parityRaw (makeVac c (parityMap x)) = makeVac c' x := by
  have hf := Framed.slice hg hs
  have hj : (jacmat parityMap x).det ≠ 0 := by rw [jacmat_parityMap]; exact parityQ_ne
  have hn : (makeVac c (parityMap x)).cof.det ≠ 0 := by
    rw [makeVac, make_cof (m := fun z => sliceCoframe (c.g z)) hf.det]; exact hf.det
  rw [parityRaw_coord, ← transform_eq hn hj (differentiableAt_const _)
    (Eventually.of_forall fun _ => parityGauge)]
  unfold makeVac
  refine transform_make hf ho hd cd_parityMap hj parityGauge parityH_Y ?_ ?_ ?_ ?_
  · simp only [parityH, parabolic_factor, one_pow, one_smul, Coord.pullback, jacmat_parityMap]
    exact hg'
  · rw [parityH, parabolic_factor]
    simpa only [one_mul] using ho'
  · filter_upwards [hg'] with z hz
    rw [hz, parityQ_sliceCoframe, jacmat_parityMap, parityH,
      parabolic_factor, one_smul, parabolic_quotientMap]
  · rw [hd', jacmat_parityMap, parityH, parabolic_factor, one_smul]

lemma pairSkew_of_frequently {f : V 4 → T4 4} {x : V 4}
    (hf : ContinuousAt f x) (hs : ∃ᶠ z in 𝓝 x, PairSkew (f z)) :
    PairSkew (f x) := by
  simp only [continuousAt_pi] at hf
  constructor <;> intro l k i j
  · exact tendsto_nhds_unique_of_frequently_eq (hf l k i j) ((hf k l i j).neg)
      (hs.mono fun _ hz => hz.left ..)
  · exact tendsto_nhds_unique_of_frequently_eq (hf l k i j) ((hf l k j i).neg)
      (hs.mono fun _ hz => hz.right ..)

section
open scoped TensorRing.Gen
variable [CurvatureAPI]

lemma defect_pairSkew {g : V 4 → Mat 4 4} {x : V 4}
    (hg : Coord.IsMetricAt 2 g x) (κ a : ℝ) :
    PairSkew (a • defect κ g x) := by
  constructor <;> intro l k i j <;> simp only [Pi.smul_apply, smul_eq_mul, defect]
  · rw [hg.riemann_skew_left]; ring
  · rw [hg.riemann_skew_right]; ring

lemma pull_defect {g g' : V 4 → Mat 4 4} {x : V 4} {y : V 4 → V 4}
    (hg : Coord.IsMetricAt 2 g (y x)) (hy : ContDiffAt ℝ 3 y x)
    (hj : (jacmat y x).det ≠ 0)
    (he : g' =ᶠ[𝓝 x] Coord.pullback y g) (κ a : ℝ) :
    a • defect κ g' x = pull4 (a • defect κ g (y x)) (jacmat y x) := by
  funext l k i j
  simp only [defect, Coord.riemann_congr he, he.eq_of_nhds, hg.riemann_pullback hy hj,
    pull4, eval4, Pi.smul_apply, smul_eq_mul]
  simp only [Coord.pullback, pull, Matrix.mul_apply, transpose_apply, col_apply]
  tensor_ring

lemma divided_match {c c' : Cap} {x : V 4} {κ : ℝ}
    {y : V 4 → V 4} (hy : ContDiffAt ℝ 3 y x)
    (hj : (jacmat y x).det ≠ 0)
    (hg : Coord.IsMetricAt 2 c.g (y x))
    (ho : ContDiffAt ℝ 2 c.Ω (y x))
    (hd : ContinuousAt c.d (y x)) (hd' : ContinuousAt c'.d x)
    (hg' : c'.g =ᶠ[𝓝 x] Coord.pullback y c.g)
    (ho' : c'.Ω =ᶠ[𝓝 x] c.Ω ∘ y)
    (hfreq : ∃ᶠ z in 𝓝 x, c'.Ω z ≠ 0 ∧
      c'.d z = c'.Ω z • defect κ c'.physical z ∧
      c.d (y z) = c.Ω (y z) • defect κ c.physical (y z)) :
    PairSkew (c.d (y x)) ∧ c'.d x = pull4 (c.d (y x)) (jacmat y x) := by
  have he : c'.physical =ᶠ[𝓝 x] Coord.pullback y c.physical := by
    filter_upwards [hg', ho'] with z gz oz
    simp only [Cap.physical, oz, gz, Coord.pullback, smul_pull, Function.comp_apply]
  have hjc := (hy.jacmat (show (2:ℕ∞ω)+1 ≤ 3 by decide)).continuousAt
  have hf : ∃ᶠ z in 𝓝 x,
      PairSkew (c.d (y z)) ∧ c'.d z = pull4 (c.d (y z)) (jacmat y z) := by
    apply hfreq.mp
    filter_upwards [hy.eventually (by decide), hjc.matrix_det.eventually_ne hj,
      hy.continuousAt.eventually (hg.eventually (by decide)),
      hy.continuousAt.eventually (ho.eventually (by decide)),
      he.eventuallyEq_nhds, ho'] with z yz jz gz oz ez rz h
    change c'.Ω z = c.Ω (y z) at rz
    have nz : c.Ω (y z) ≠ 0 := rz ▸ h.1
    have hp : Coord.IsMetricAt 2 c.physical (y z) := by
      refine ⟨((oz.inv nz).pow _).smul gz.contDiffAt,
        gz.eventually_isSymm.mono (fun _ hu => hu.smul _), ?_⟩
      rw [Cap.physical, det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero nz))) gz.det_ne
    rw [h.2.1, h.2.2, rz]
    exact ⟨defect_pairSkew hp .., pull_defect hp yz jz ez ..⟩
  have hc : Continuous (fun p : T4 4 × Mat 4 4 => pull4 p.1 p.2) := by poly_fam
  have hd₁ := hd.comp hy.continuousAt
  have ha : ContinuousAt (fun z => pull4 (c.d (y z)) (jacmat y z)) x := by
    have hu := hc.continuousAt.tendsto.comp (hd₁.prodMk_nhds hjc)
    exact hu
  exact ⟨pairSkew_of_frequently (f := c.d ∘ y) (x := x) hd₁ (hf.mono fun _ h => h.1),
    tendsto_nhds_unique_of_frequently_eq hd' ha (hf.mono fun _ h => h.2)⟩

lemma parity_makeVac [GeometryAPI] [GaugeAPI] [TransformAPI]
    {c c' : Cap} {x : V 4} {κ : ℝ}
    (hg : ContDiffAt ℝ 4 c.g (parityMap x))
    (ho : ContDiffAt ℝ 4 c.Ω (parityMap x))
    (hs : ∀ᶠ z in 𝓝 (parityMap x), Sliced (c.g z))
    (hd : ContinuousAt c.d (parityMap x))
    (hd' : ContinuousAt c'.d x)
    (hg' : c'.g =ᶠ[𝓝 x] fun z => pull (c.g (parityMap z)) parityQ)
    (ho' : c'.Ω =ᶠ[𝓝 x] fun z => c.Ω (parityMap z))
    (hfreq : ∃ᶠ z in 𝓝 x, c'.Ω z ≠ 0 ∧
      c'.d z = c'.Ω z • defect κ c'.physical z ∧
      c.d (parityMap z) = c.Ω (parityMap z) • defect κ c.physical (parityMap z)) :
    parityRaw (makeVac c (parityMap x)) = makeVac c' x := by
  have hm : c'.g =ᶠ[𝓝 x] Coord.pullback parityMap c.g := by
    filter_upwards [hg'] with z hz
    rwa [Coord.pullback, jacmat_parityMap]
  obtain ⟨hp, he⟩ := divided_match cd_parityMap
    (by rw [jacmat_parityMap]; exact parityQ_ne)
    (((Framed.slice hg hs).of_le (by decide)).isMetricAt)
    (ho.of_le (by decide)) hd hd' hm ho' hfreq
  rw [jacmat_parityMap] at he
  exact parity_makeVac_direct hg ho hs hp hg' ho' he

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
