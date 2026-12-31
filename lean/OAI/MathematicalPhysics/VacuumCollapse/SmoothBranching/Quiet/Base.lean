module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Guard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI

/-!
# Quiet caps: static edge, alignment and changes of coordinates

The `edge` is a patch of the static model including Scri. We relate its
double-null and cap charts and give in particular its divided curvature:
the Weyl tensor vanishes at Scri so we can divide smoothly.

Quiet legs have to be matched exactly on collar neighborhoods for
later gluings. Cf. Zc2–3 and Ak1. We are free to change gauge to
arrange this (`makeRecolor`): prescribe compatible target collars,
apply Cartan recoloring at the bottom, then extend the coordinate
and scale change. We give details of how to preserve temporal
slicing and transport the cap walls in this process. This also
provides normalized starting legs (`Past.prepare`, `Future.prepare`)
for the perturbation argument.

The edge scaling lemmas and `WallMap` will also be useful for
homotheties: in a cap zoom one can dilate only space, since the
preferred bend time is dimensionless.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan Coord _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

/-! ## Weyl and Scri identities -/

section Conformal
variable {c : Cap} {p : V 4}

lemma physical_rescale (hc : ContDiffAt ℝ 2 c.Ω p) (hne : c.Ω p ≠ 0) :
    ∀ᶠ x in 𝓝 p, c.g x = c.Ω x ^ 2 • c.physical x := by
  filter_upwards [hc.continuousAt.eventually_ne hne] with x hx
  rw [Cap.physical, smul_smul, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_smul]

lemma defect_zero (g : V 4 → Mat 4 4) (x) :
    defect 0 g x = riemann g x := by
  funext l k i j
  simp [defect]

lemma schouten_vacuum {g : V 4 → Mat 4 4} (hg : IsMetricAt 2 g p)
    (h : ricci g p = 0) :
    schouten g p = 0 := by
  simpa [h] using hg.schouten_eq_iff 0

lemma conformal_defect [ConformalAPI] (hg : IsMetricAt 2 c.g p)
    (hh : IsMetricAt 2 c.physical p)
    (ho : ContDiffAt ℝ 2 c.Ω p) (hne : c.Ω p ≠ 0)
    (h : ricci c.physical p = 0) :
    weyl c.g p = c.Ω p • (c.Ω p • defect 0 c.physical p) := by
  rw [hg.conformal_weyl hh ho hne (physical_rescale ho hne),
    weyl, schouten_vacuum hh h, kulkarni_zero, sub_zero, defect_zero,
    smul_smul, pow_two]

public theorem makeWeylAPI [ConformalAPI] : WeylAPI where
  divided {c k p} h hk := by
    have hc := h.of_le hk
    have hg := hc.toRegular.isMetricAt
    refine tendsto_nhds_unique_of_frequently_eq
      (hg.weyl_contDiffAt (s := 0) (by decide)).continuousAt
      (hc.cd_Ω.continuousAt.smul hc.cd_d.continuousAt) ?_
    exact ((mem_closure_iff_frequently.mp hc.dense.self_of_nhds).and_eventually
      (hc.eventually (by decide))).mono fun _ ⟨hne, hc⟩ =>
        (conformal_defect hc.toRegular.isMetricAt (hc.toRegular.physical_isMetricAt hne)
          hc.cd_Ω hne (hc.ricci.self_of_nhds hne)).trans
            (congrArg _ (hc.divided.self_of_nhds hne).symm)
  congr {c c' k p} hc hc' hg ho := by
    have h := Cap.physical_congr hg ho
    have hne : ∀ᶠ q in 𝓝 p, c.Ω q ≠ 0 → c.d q = c'.d q := by
      filter_upwards [hc.divided, hc'.divided, ho, h.eventuallyEq_nhds] with q hd hd' ho h hn
      rw [hd hn, ho, hd' (ho ▸ hn), defect_congr h]
    filter_upwards [(hc.cd_d.of_le bot_le).eventually (by decide),
      (hc'.cd_d.of_le bot_le).eventually (by decide),
      hc.dense, hne.eventually_nhds] with q h h' hd hn
    exact tendsto_nhds_unique_of_frequently_eq h.continuousAt h'.continuousAt <|
      ((mem_closure_iff_frequently.mp hd).and_eventually hn).mono fun _ hh => hh.2 hh.1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makeWeylAPI

/-- Nullness, including possible vanishing, of the Scri normal. -/
public lemma vacuum_null [ConformalAPI] (hc : c.Vacuum 2 p) (h0 : c.Ω p = 0) :
    bil (c.g p) (gradUp c.g c.Ω p) (gradUp c.g c.Ω p) = 0 := by
  let n x := gradUp c.g c.Ω x
  let b x := fderiv ℝ c.Ω x (n x)
  let lhs x := (2 * c.Ω x ^ 2) • (0 - schouten c.g x)
  let rhs x := (2 * c.Ω x) • hessian c.g c.Ω x - b x • c.g x
  have hg := hc.toRegular.isMetricAt
  have hu := hc.cd_Ω
  have U := hu.continuousAt
  have hs := hc.sliced.self_of_nhds
  have hL : ContinuousAt lhs p :=
    (continuousAt_const.mul (U.pow _)).smul (continuousAt_const.sub
      (hg.schouten_contDiffAt (s := 0) (by decide)).continuousAt)
  have hn : ContinuousAt n p :=
    (grad_cd (k := 1) hs (hc.cd_g.of_le (by decide)) hu).continuousAt
  have hb : ContinuousAt b p := (hu.continuousAt_fderiv (by decide)).clm_apply hn
  have hR : ContinuousAt rhs p :=
    ((continuousAt_const.mul U).smul
      ((hg.of_le (by decide)).hessian_contDiffAt (r := 0) hu).continuousAt).sub
      (hb.smul hc.cd_g.continuousAt)
  have e : lhs p = rhs p := by
    apply tendsto_nhds_unique_of_frequently_eq hL hR
    refine ((mem_closure_iff_frequently.mp hc.dense.self_of_nhds).and_eventually
      (hc.eventually (by decide))).mono fun x ⟨hne, hx⟩ => ?_
    have hh := hx.toRegular.physical_isMetricAt hne
    unfold lhs rhs b
    rw [← schouten_vacuum hh (hx.ricci.self_of_nhds hne), ← grad_dot]
    exact hx.toRegular.isMetricAt.conformal_schouten hh hx.cd_Ω hne (physical_rescale hx.cd_Ω hne)
  unfold lhs rhs at e
  have gne : c.g p ≠ 0 := fun h => hs.det_ne (by rw [h, Matrix.det_zero])
  have hh : -(b p • c.g p) = 0 := by simpa [h0] using e.symm
  rw [← df hs c.Ω]
  exact (smul_eq_zero.mp (neg_eq_zero.mp hh)).resolve_right gne

end Conformal

/-! ## Division across a graph -/

lemma graph_ratio_cd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : V 4 → E} {Ω : V 4 → ℝ} {p : V 4} {B : V 3 → ℝ}
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ Ω q ∧ ContDiffAt ℝ ∞ f q ∧
      (Ω q = 0 ↔ q 0 = B (sp q)) ∧ (Ω q = 0 → f q = 0))
    (hB : ContDiffAt ℝ ∞ B (sp p)) (hd : Ω p = 0 → pd 0 Ω p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => if Ω q = 0
      then (pd 0 Ω q)⁻¹ • pd 0 f q
      else (Ω q)⁻¹ • f q) p := by
  by_cases hp : Ω p = 0
  swap
  · have ⟨ho, hf, _⟩ := hc.self_of_nhds
    apply ((ho.inv hp).smul hf).congr_of_eventuallyEq
    filter_upwards [ho.continuousAt.eventually_ne hp] using fun _ h => ite_eq_right h
  obtain ⟨U, uh, hU, hpU⟩ := mem_nhds_iff.mp hc
  obtain ⟨K, hKp, hK, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hpU)
  let r q := tx (B (sp q)) (sp q)
  let d q := q 0 - B (sp q)
  have rc : ContDiffAt ℝ ∞ r p :=
    (hB.comp p contDiff_sp.contDiffAt).tx contDiff_sp.contDiffAt
  have re : r p = p := by
    unfold r; rw [← (uh hpU).2.2.1.mp hp, tx_sp]
  have hr : ∀ᶠ q in 𝓝 p, r q ∈ K := rc.continuousAt.eventually (by rw [re]; exact hKp)
  obtain ⟨S, Sc, Se, Sd⟩ := PDE.exists_secant_on (n := ⊤) (f := Ω) hK hU hKU
    (by simpa using (show ContDiffOn ℝ ∞ Ω U from
      fun _ h => (uh h).1.contDiffWithinAt))
  obtain ⟨T, Tc, Te, Td⟩ := PDE.exists_secant_on (n := ⊤) (f := f) hK hU hKU
    (by simpa using (show ContDiffOn ℝ ∞ f U from
      fun _ h => (uh h).2.1.contDiffWithinAt))
  let e : V 4 := Pi.single 0 1
  let o q := S (q, r q) e
  let g q := T (q, r q) e
  have oc : ContDiffAt ℝ ∞ o p :=
    (Sc.comp_contDiffAt p (contDiffAt_id.prodMk rc)).clm_apply contDiffAt_const
  have gc : ContDiffAt ℝ ∞ g p :=
    (Tc.comp_contDiffAt p (contDiffAt_id.prodMk rc)).clm_apply contDiffAt_const
  have on : o p ≠ 0 := by
    unfold o
    rw [re, Sd p (mem_of_mem_nhds hKp)]
    exact hd hp
  apply ((oc.inv on).smul gc).congr_of_eventuallyEq
  filter_upwards [hKp, hr] with q hq hqr
  change (if Ω q = 0 then _ else _) = (o q)⁻¹ • g q
  split_ifs with hz
  · have eq : r q = q := by
      unfold r; rw [← (uh (hKU hq)).2.2.1.mp hz, tx_sp]
    unfold o g; rw [eq, Sd _ hq, Td _ hq]; rfl
  · have hrq := (uh (hKU hqr)).2.2
    have hro : Ω (r q) = 0 := hrq.1.mpr (by simp [r])
    have h1 := Se _ hq _ hqr
    have h2 := Te _ hq _ hqr
    have ds : q - r q = d q • e := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [r, d, e, sp]
    rw [hro, sub_zero, ds, map_smul, smul_eq_mul] at h1
    rw [hrq.2 hro, sub_zero, ds, map_smul] at h2
    have dne := left_ne_zero_of_mul (h1.symm.trans_ne hz)
    rw [h1, h2, mul_inv_rev, mul_smul, inv_smul_smul₀ dne]

/-! ## Static edge -/

section Edge
open Static

lemma denominator_pos (t : ℝ) :
    0 < 1 + Real.smoothTransition (4*t-1) * (t-1) := by
  rcases le_or_gt (4*t-1) 0 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul, add_zero]
    exact zero_lt_one
  rcases le_or_gt 1 t with ht|ht
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
      (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ht))
  have := mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one (4*t-1))
    (sub_nonpos.mpr ht.le)
  linarith

variable {m R : ℝ} {p : V 4}

lemma weight_pos (hR : 0 < R) (y) : 0 < edgeWeight R y :=
  div_pos hR (denominator_pos _)

lemma smooth_weight (R : ℝ) : ContDiff ℝ ∞ (edgeWeight R) := by
  have ht : ContDiff ℝ ∞ (fun y => R*y) := contDiff_const.mul contDiff_id
  exact contDiff_const.div (contDiff_const.add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul ht).sub contDiff_const)).mul (ht.sub contDiff_const)))
    fun _ => (denominator_pos _).ne'

lemma pos_iff (hR : 0 < R) : 0 < (edge m R).Ω p ↔ 0 < bend m R p 0 :=
  (mul_pos_iff_of_pos_left (weight_pos hR _)).trans Far.y_pos

lemma zero_iff (hR : 0 < R) : (edge m R).Ω p = 0 ↔ bend m R p 0 = 0 :=
  (mul_eq_zero_iff_left (weight_pos hR _).ne').trans Far.y_eq_zero

lemma physical (hR : 0 < R) :
    (edge m R).physical = pullback (bend m R) (Far.phys (h m)) := by
  funext p
  simp only [Cap.physical, edge, edgeΩ, edgeMetric, smul_smul, pullback, SmoothBranching.pull, Far.phys,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_inv_rev, mul_pow, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (weight_pos hR _).ne', one_pow, mul_one]

lemma graph (hR : 0 < R) : (edge m R).Ω p = 0 ↔ p 0 = B m R (sp p) := by
  rw [zero_iff hR, bend_zero, sub_eq_zero, eq_comm]

lemma dense (hR : 0 < R) : p ∈ closure {u | (edge m R).Ω u ≠ 0} := by
  by_cases hp : p 0 = B m R (sp p)
  swap
  · exact subset_closure ((graph hR).not.mpr hp)
  have tend : Tendsto (fun t => tx t (sp p)) (𝓝[≠] p 0) (𝓝 p) := by
    have cont : Continuous (fun t => tx t (sp p)) := continuous_id.tx continuous_const
    have := cont.tendsto (p 0)
    rw [tx_sp] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [mem_closure_iff_frequently]
  apply tend.frequently
  have hf : ∀ᶠ t in 𝓝[≠] p 0, t ≠ p 0 := self_mem_nhdsWithin
  exact hf.frequently.mono fun t ht => by
    change (edge m R).Ω (tx t (sp p)) ≠ 0
    rw [Ne, graph hR, sp_tx, ← hp]
    exact ht

structure Here (m R : ℝ) (p : V 4) : Prop where
  pos : 0 < R
  zone : Zone m (bend m R p)
  sliced : Sliced (pullback (bend m R) (h m) p)

namespace Here
variable (z : Here m R p)
include z

lemma outer : Outer m (sp p) := sp_bend .. ▸ z.zone.outer

variable [Static.API]

lemma cd : ContDiffAt ℝ ∞ (bend m R) p := API.bend_cd R z.outer

lemma det : (jacmat (bend m R) p).det ≠ 0 := API.bend_det R z.outer

lemma y_cd : ContDiffAt ℝ ∞ (fun q => Far.y (bend m R q)) p :=
  (Far.contDiffAt_y z.zone.sp_ne).comp p z.cd

lemma w_cd : ContDiffAt ℝ ∞ (fun q => edgeWeight R (Far.y (bend m R q))) p :=
  (smooth_weight R).comp_contDiffAt p z.y_cd

lemma Ω_cd : ContDiffAt ℝ ∞ (edge m R).Ω p := z.w_cd.mul z.y_cd

lemma met : IsMetricAt ∞ (pullback (bend m R) (h m)) p :=
  z.zone.zoneFacts.metric.pullback (by simpa using z.cd) z.det

lemma near : ∀ᶠ q in 𝓝 p, Here m R q := by
  filter_upwards [z.cd.continuousAt.eventually z.zone.eventually, z.met.eventually_isSymm,
    z.met.contDiffAt.continuousAt.eventually z.sliced.eventually_symm] with q hq he hs
  exact ⟨z.pos, hq, hs he⟩

omit [Static.API] in
lemma sliced_edge : Sliced ((edge m R).g p) :=
  (sliced_smul_iff (pow_pos (weight_pos z.pos _) 2)).mpr z.sliced

lemma metric : IsMetricAt ∞ (edge m R).g p :=
  ⟨(z.w_cd.pow _).smul z.met.contDiffAt,
    z.near.mono fun _ h => h.sliced_edge.isSymm, z.sliced_edge.det_ne⟩

lemma physical_metric (hn : (edge m R).Ω p ≠ 0) :
    IsMetricAt ∞ (edge m R).physical p := by
  rw [physical z.pos]
  exact (z.zone.metric_phys ((zero_iff z.pos).not.mp hn)).pullback (by simpa using z.cd) z.det

lemma ric [CurvatureAPI] (hn : (edge m R).Ω p ≠ 0) :
    ricci (edge m R).physical p = 0 := by
  have hx := (zero_iff z.pos).not.mp hn
  rw [physical z.pos, ((z.zone.metric_phys hx).of_le (by decide)).ricci_pullback
    (z.cd.of_le (by decide)) z.det, pullback, z.zone.ricci_phys hx, SmoothBranching.pull, mul_zero, zero_mul]

lemma zero_weyl [CurvatureAPI] [ConformalAPI] (hs : (edge m R).Ω p = 0) :
    weyl (edge m R).g p = 0 := by
  have hk : (2 : ℕ∞ω) ≤ ∞ := by decide
  rw [(z.metric.of_le hk).conformal_weyl (z.met.of_le hk) (z.w_cd.of_le hk)
      (weight_pos z.pos _).ne' (Eventually.of_forall fun _ => rfl),
    (z.zone.zoneFacts.metric.of_le hk).weyl_pullback (z.cd.of_le (by decide)) z.det,
    z.zone.weyl_scri ((zero_iff z.pos).mp hs)]
  have pzero (A) : pull4 (0 : T4 4) (A : Mat 4 4) = 0 := by
    funext l k i j
    simp [pull4, eval4]
  rw [pzero, smul_zero]

lemma bend_deriv :
    fderiv ℝ (bend m R) p (Pi.single 0 1) = -(Pi.single 0 1) := by
  have hdp : HasFDerivAt (bend m R) (fderiv ℝ (bend m R) p) (tx (p 0) (sp p)) := by
    rw [tx_sp]
    exact (z.cd.differentiableAt (by decide)).hasFDerivAt
  have hx := hdp.comp_hasDerivAt
    (p 0) (hasDerivAt_tx_left' (p 0) (sp p))
  have h := (hasDerivAt_tx_left' (B m R (sp p) - p 0) (sp p)).scomp
    (p 0) ((hasDerivAt_id (p 0)).const_sub (B m R (sp p)))
  apply hx.unique
  simpa [Function.comp_def, bend] using h

lemma negative (hs : (edge m R).Ω p = 0) : pd 0 (edge m R).Ω p < 0 := by
  let e : V 4 := Pi.single 0 1
  have hy : fderiv ℝ (fun q => Far.y (bend m R q)) p e < 0 := by
    rw [fderiv_fun_comp p (Far.differentiableAt_y z.zone.sp_ne)
      (z.cd.differentiableAt (by decide)), ContinuousLinearMap.comp_apply,
      z.bend_deriv, map_neg, neg_neg_iff_pos, Far.fderiv_y, dotProduct_single_one,
      Far.dy_zero z.zone.sp_ne]
    exact Real.exp_pos _
  let w q := edgeWeight R (Far.y (bend m R q))
  let y q := Far.y (bend m R q)
  have hy0 : y p = 0 := Far.y_eq_zero.mpr ((zero_iff z.pos).mp hs)
  change fderiv ℝ (w * y) p e < 0
  have hw : DifferentiableAt ℝ w p := z.w_cd.differentiableAt (by decide)
  have hyd : DifferentiableAt ℝ y p := z.y_cd.differentiableAt (by decide)
  rw [fderiv_mul hw hyd, hy0, zero_smul, add_zero]
  exact mul_neg_of_pos_of_neg (weight_pos z.pos _) hy

lemma vacuum [CurvatureAPI] [ConformalAPI] : (edge m R).Vacuum ∞ p where
  cd_g := z.metric.contDiffAt
  cd_Ω := z.Ω_cd
  cd_d := graph_ratio_cd (z.near.mono fun _ h =>
    ⟨h.Ω_cd, h.metric.weyl_contDiffAt (by decide), graph z.pos, h.zero_weyl⟩)
      (z.outer.outerFacts.B_cd _) (fun h => (z.negative h).ne)
  sliced := z.near.mono fun _ h => h.sliced_edge
  dense := Eventually.of_forall fun _ => dense z.pos
  divided := by
    have hk : (2 : ℕ∞ω) ≤ ∞ := by decide
    filter_upwards [z.near] with q h hn
    exact (ite_eq_right hn).trans (by
      change ((edge m R).Ω q)⁻¹ • weyl (edge m R).g q = _
      rw [conformal_defect (h.metric.of_le hk)
        ((h.physical_metric hn).of_le hk) (h.Ω_cd.of_le hk) hn (h.ric hn),
        inv_smul_smul₀ hn])
  ricci := z.near.mono fun _ h => h.ric

lemma outflow [CurvatureAPI] [ConformalAPI] (he : (edge m R).Ω p = 0) :
    Outflow (edge m R) (edge m R).Ω p := by
  let g := (edge m R).g p
  let v := gradUp (edge m R).g (edge m R).Ω p
  let e : V 4 := Pi.single 0 1
  have hv : bil g v v = 0 := vacuum_null (z.vacuum.of_le (by decide)) he
  have ee : bil g e e = 0 := by
    simp only [g, edge, edgeMetric, smul_bil, pullback, bil_pull, jacmat_mulVec, e]
    rw [z.bend_deriv, bil_neg_left, bil_neg_right, z.zone.zoneFacts.dn.bil_Y,
      dotProduct_single_one, Far.dt_zero z.zone.sp_ne]
    simp
  have hs : Sliced g := z.sliced_edge
  refine ⟨lt_of_not_ge (a := 0) (b := v 0) (fun h => ?_), hv⟩
  have neg : bil g e v < 0 := (df z.sliced_edge (edge m R).Ω e).symm.trans_lt (z.negative he)
  have hle : bil g e (-v) ≤ 0 := hs.good.bil_causal
    (hs.causal_iff.mpr ⟨ee.le, by simp [e]⟩)
    (hs.causal_iff.mpr ⟨by rw [bil_neg_left, bil_neg_right, hv, neg_neg], neg_nonneg.mpr h⟩)
  rw [bil_neg_right] at hle
  exact not_lt_of_ge hle (neg_pos.mpr neg)

end Here

variable {x : V 3}

lemma rad_pos (h : 20000 * m < R) (hx : Outer m x) : 0 < R :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) hx.1) h

lemma bend0 : bend m R (tx 0 x) 0 = B m R x := by simp

lemma weight_one {y : ℝ} (h : 1/2 < R*y) : edgeWeight R y * y = 1 := by
  have he : Real.smoothTransition (4*(R*y)-1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [edgeWeight]
  rw [he, one_mul, add_sub_cancel, div_mul_eq_mul_div, div_self (by linarith : R*y ≠ 0)]

lemma y_formula (hx : sp p ≠ 0) : Far.y p = p 0 / rad (sp p) := by
  rw [Far.y, ← Far.exp_neg_t hx, Real.exp_neg, div_inv_eq_mul, mul_comm]

variable [Static.API]

lemma bottom_here (hR : 20000 * m < R) (hx : Outer m x) (hr : rad x ≤ 10 * R) :
    Here m R (tx 0 x) :=
  have hp := rad_pos hR hx
  have hz := hx.outerFacts.bend_zone hp.le
  ⟨hp, hz, API.sliced_bend hz hp
    (bend0 ▸ (hx.outerFacts.B_nonneg R).mpr hr) le_rfl⟩

variable [CurvatureAPI] [ConformalAPI]

public theorem makeEdgeAPI : EdgeAPI where
  edgeWeight_pos := weight_pos
  contDiff_edgeWeight := smooth_weight
  physical _ := physical
  Ω_pos_iff _ h _ := pos_iff h
  Ω_zero_iff _ h _ := zero_iff h
  vacuum h hz hs := (Here.mk h hz hs).near.mono fun _ z => z.vacuum
  outflow h hz hs := (Here.mk h hz hs).outflow
  pos_bottom h hx := by rw [pos_iff (rad_pos h hx), bend0, hx.outerFacts.B_pos]
  zero_bottom h hx := by
    rw [zero_iff (rad_pos h hx), bend0, eq_comm, le_antisymm_iff, ← not_lt (b := B ..),
      hx.outerFacts.B_nonneg, hx.outerFacts.B_pos, not_lt, le_antisymm_iff]
  vacuum_bottom h hx hr := (bottom_here h hx hr).near.mono fun _ z => z.vacuum
  inner {m R x} h hx hr := by
    have hp := rad_pos h hx
    have z := bottom_here h hx (by linarith)
    have ht : 1/2 < R * Far.y (bend m R (tx 0 x)) := by
      rw [y_formula z.zone.sp_ne, bend0, sp_bend, sp_tx, mul_div_assoc', lt_div_iff₀ hx.rad_pos,
        B_eq_F hx.rad_pos hr.le]
      linarith [mul_lt_mul_of_pos_left hx.outerFacts.F_lower hp]
    rw [physical hp]
    exact ⟨((continuousAt_const.mul z.y_cd.continuousAt).eventually (lt_mem_nhds ht)).mono
      fun _ => weight_one, hx.bottomFacts.sliceData hr⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makeEdgeAPI

end Edge

/-! ## Scaling -/

section StaticScale

open Static

variable {p : V 4} {c m R : ℝ}

lemma weight_dil (hc : 0 < c) (hz : Zone m (bend m R p)) :
    Far.y (bend (c*m) (c*R) (dil c p)) = Far.y (bend m R p) / c ∧
    edgeWeight (c*R) (Far.y (bend (c*m) (c*R) (dil c p))) =
      c * edgeWeight R (Far.y (bend m R p)) := by
  have e : Far.y (dil c (bend m R p)) = Far.y (bend m R p) / c := by
    rw [y_formula ((zone_dil hc).mpr hz).sp_ne, y_formula hz.sp_ne,
      sp_dil, dil_zero, rad_smul, abs_of_pos hc, mul_comm c, div_mul_eq_div_div]
  rw [bend_dil hc, e, and_iff_right rfl]
  simp only [edgeWeight]
  rw [mul_div_assoc', mul_assoc c, mul_div_cancel_left₀ _ hc.ne', mul_div_assoc]

public lemma edge_Ω_dil (hc : 0 < c) (hz : Zone m (bend m R p)) :
    (edge (c*m) (c*R)).Ω (dil c p) = (edge m R).Ω p := by
  simp only [edge, edgeΩ]
  obtain ⟨he, hw⟩ := weight_dil hc hz
  rw [hw, he, mul_div_assoc', mul_assoc c, mul_div_cancel_left₀ _ hc.ne']

lemma cd_dil (c : ℝ) {k : ℕ∞ω} : ContDiffAt ℝ k (dil c) p :=
  ((contDiff_apply ℝ ℝ _).contDiffAt).tx (contDiffAt_id.sp.const_smul _)

public lemma edge_pull_dil [Static.API] (hc : 0 < c) (hz : Zone m (bend m R p)) :
    pullback (dil c) (edge (c*m) (c*R)).g p = c ^ 2 • (edge m R).g p := by
  have ho : Outer m (sp p) := sp_bend m R p ▸ hz.outer
  have hd : ∀ q, DifferentiableAt ℝ (dil c) q :=
    fun _ => (cd_dil (k := 1) c).differentiableAt (by decide)
  have commute :
      pullback (dil c) (pullback (bend (c*m) (c*R)) (h (c*m))) p =
      pullback (bend m R) (h m) p := by
    have ho' : Outer (c*m) (sp (dil c p)) := by rw [sp_dil, outer_smul hc]; exact ho
    rw [← pullback_comp ((API.bend_cd _ ho').differentiableAt (by decide)) (hd _),
      show bend _ _ ∘ dil c = dil c ∘ bend m R from funext fun _ => bend_dil hc,
      pullback_comp (hd _) ((API.bend_cd _ ho).differentiableAt (by decide))]
    rw [pullback, hz.zoneFacts.pull_dil hc]
    rfl
  rw [pullback]
  simp only [edge, edgeMetric]
  rw [smul_pull, (weight_dil hc hz).2, mul_pow, ← smul_smul, ← commute]
  rfl

end StaticScale

/-! ## Changes of cap coordinates and scale

We transport the walls by local formulas (null normals and products).
This handles both homotheties and collar recoloring; behavior *at* a
past pole is left separate, as there the changes are more restricted.
-/

/-- An invertible linear map, preserving forward temporal slicing. -/
public structure FacesForward (g J : Mat 4 4) : Prop where
  sliced : Sliced g
  det_ne : J.det ≠ 0
  temporal : ((Cone.ofSlice g).pull J).temporal (Pi.single 0 1)

namespace FacesForward
open Cone.Extensions

variable {g J : Mat 4 4}

lemma sliced_pull (h : FacesForward g J) : Sliced (pull g J) :=
  (h.sliced.good.pull h.det_ne).sliced h.temporal

public lemma horizontal (hg : Sliced g) (hj : J.det ≠ 0)
    {a : ℝ} (ha : 0 < a) (h : ∀ v, (J *ᵥ v) 0 = a * v 0) : FacesForward g J := by
  refine ⟨hg, hj, ?_⟩
  rw [← Cone.ofSlice_pull _ (fun v => by rw [h, mul_pos_iff_of_pos_left ha])]
  exact (hg.pull_of_zero hj (fun v hv => by rw [h, hv, mul_zero])).temporal

lemma one (hg : Sliced g) : FacesForward g 1 :=
  horizontal hg (by simp) one_pos fun _ => by rw [Matrix.one_mulVec, one_mul]

lemma stable {X : Type*} {l : Filter X} {g' J' : X → Mat 4 4} (h : FacesForward g J)
    (hg : Tendsto g' l (𝓝 g)) (hj : Tendsto J' l (𝓝 J)) (hs : ∀ᶠ x in l, Sliced (g' x)) :
    ∀ᶠ x in l, FacesForward (g' x) (J' x) := by
  have hc := (hg.cone_ofSlice h.sliced (hs.mono fun _ hx => hx.isSymm)).cone_pull
    hj h.sliced.good h.det_ne
  filter_upwards [hs, hj.matrix_det.eventually (compl_singleton_mem_nhds h.det_ne),
    hc.eventually_temporal tendsto_const_nhds h.temporal]
    with x hx hd ht using ⟨hx, hd, ht⟩

end FacesForward

public structure WallAt (k : ℕ∞ω) (c c' : Cap) (y : V 4 → V 4) (p : V 4) : Prop where
  faces : FacesForward (c.g (y p)) (jacmat y p)
  cd : ContDiffAt ℝ k y p
  diff : DifferentiableAt ℝ c.Ω (y p)
  metric : ∃ w : ℝ, 0 < w ∧ c'.g p = w • pullback y c.g p
  scale : ∃ b : V 4 → ℝ, 0 < b p ∧ DifferentiableAt ℝ b p ∧
    c'.Ω =ᶠ[𝓝 p] fun q => b q * c.Ω (y q)

public structure WallMap (k : ℕ∞ω) (c c' : Cap) (K : Set (V 4)) (y : V 4 → V 4) : Prop where
  order : k ≠ 0
  compact : IsCompact (y ⁻¹' K)
  nonneg (p) : 0 ≤ (y p) 0 ↔ 0 ≤ p 0
  pos (p) : 0 < (y p) 0 ↔ 0 < p 0
  reg {p} : y p ∈ K → ∀ᶠ q in 𝓝 p, WallAt k c c' y q

section Wall
variable {k : ℕ∞ω} {c c' : Cap} {K : Set (V 4)} {y : V 4 → V 4} {p : V 4}

namespace WallAt

lemma signs (h : WallAt k c c' y p) :
    (0 ≤ c.Ω (y p) ↔ 0 ≤ c'.Ω p) ∧ (c.Ω (y p) = 0 ↔ c'.Ω p = 0) := by
  obtain ⟨_, hb, _, he⟩ := h.scale
  rw [he.eq_of_nhds, mul_nonneg_iff_of_pos_left hb, mul_eq_zero, or_iff_right hb.ne']
  exact ⟨.rfl, .rfl⟩

public lemma sliced (h : WallAt k c c' y p) : Sliced (c'.g p) := by
  obtain ⟨_, hw, he⟩ := h.metric
  rw [he]
  exact h.faces.sliced_pull.smul hw

variable {f f' : V 4 → ℝ}

public lemma gradUp (h : WallAt k c c' y p) {r : ℝ} (hr : 0 < r)
    (e : ∀ v, fderiv ℝ f' p v = r * fderiv ℝ f (y p) (jacmat y p *ᵥ v)) :
    ∃ b : ℝ, 0 < b ∧ jacmat y p *ᵥ Coord.gradUp c'.g f' p = b • Coord.gradUp c.g f (y p) := by
  obtain ⟨w, hw, he⟩ := h.metric
  refine ⟨r / w, div_pos hr hw, ext_bil_right h.faces.sliced.det_ne fun v => ?_⟩
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr h.faces.det_ne v
  rw [bil_smul_right, div_mul_eq_mul_div, eq_div_iff hw.ne', mul_comm _ w, ← bil_pull,
    ← smul_bil, ← show c'.g p = w • pull _ _ from he,
    ← df h.sliced, ← df h.faces.sliced]
  exact e u

public lemma grad_comp (h : WallAt k c c' y p) (hk : k ≠ 0)
    (hd : DifferentiableAt ℝ f (y p)) :
    ∃ b : ℝ, 0 < b ∧ jacmat y p *ᵥ Coord.gradUp c'.g (f ∘ y) p = b • Coord.gradUp c.g f (y p) :=
  h.gradUp one_pos fun v => by
    rw [one_mul, jacmat_mulVec, fderiv_comp _ hd (h.cd.differentiableAt hk)]; rfl

lemma df_zero (h : WallAt k c c' y p) (hk : k ≠ 0) (hz : c.Ω (y p) = 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ v, fderiv ℝ c'.Ω p v = a * fderiv ℝ c.Ω (y p) (jacmat y p *ᵥ v) := by
  obtain ⟨b, hb, hd, he⟩ := h.scale
  have hy := h.cd.differentiableAt hk
  refine ⟨_, hb, fun v => ?_⟩
  change c'.Ω =ᶠ[𝓝 p] b * c.Ω ∘ y at he
  rw [he.fderiv_eq, fderiv_mul hd (h.diff.comp p hy), Function.comp_apply, hz, zero_smul,
    add_zero, fderiv_comp _ h.diff hy, jacmat_mulVec]
  rfl

lemma grad_zero (h : WallAt k c c' y p) (hk : k ≠ 0) (hz : c.Ω (y p) = 0) :
    ∃ b : ℝ, 0 < b ∧ jacmat y p *ᵥ Coord.gradUp c'.g c'.Ω p = b • Coord.gradUp c.g c.Ω (y p) := by
  obtain ⟨_, hb, e⟩ := h.df_zero hk hz
  exact h.gradUp hb e

lemma out (h : WallAt k c c' y p)
    (eg : ∃ b : ℝ, 0 < b ∧ jacmat y p *ᵥ Coord.gradUp c'.g f' p = b • Coord.gradUp c.g f (y p))
    (ho : Outflow c f (y p)) : Outflow c' f' p := by
  obtain ⟨_, _, he⟩ := h.metric
  obtain ⟨b, hb, eb⟩ := eg
  constructor
  · rw [← single_one_dotProduct (0 : Fin 4) (Coord.gradUp c'.g f' p)]
    apply h.faces.temporal
    · apply Cone.causal_pull_of
      rw [eb]
      exact (h.faces.sliced.causal_iff.mpr ⟨ho.2.le, ho.1.le⟩).smul hb.le
    · intro hz
      rw [hz, Matrix.mulVec_zero] at eb
      exact smul_ne_zero hb.ne' ho.ne_zero eb.symm
  · rw [he, smul_bil, pullback, bil_pull, eb, bil_smul_left, bil_smul_right,
      ho.2, mul_zero, mul_zero, mul_zero]

lemma scri (h : WallAt k c c' y p) (hk : k ≠ 0) (hz : c'.Ω p = 0)
    (ho : c.Ω (y p) = 0 → Outflow c c.Ω (y p)) : Outflow c' c'.Ω p :=
  have he := h.signs.2.mpr hz
  h.out (h.grad_zero hk he) (ho he)

end WallAt

namespace WallMap

public lemma wall (w : WallMap k c c' K y) (hp : y p ∈ K) : WallAt k c c' y p :=
  (w.reg hp).self_of_nhds

public lemma future (w : WallMap k c c' K y) {h a} (s : FutureShape k c K h a) :
    FutureShape k c' (y ⁻¹' K) (h ∘ y) a where
  compact := w.compact
  local_iff hp := by
    filter_upwards [w.reg hp, (w.wall hp).cd.continuousAt.eventually (s.local_iff hp)]
      with q r e
    rw [mem_preimage, e, w.nonneg, r.signs.1]
    rfl
  scri hp hz := (w.wall hp).scri w.order hz (s.scri hp)
  nonneg := s.nonneg
  outside hp ht := (w.wall hp).cd.continuousAt.eventually (s.outside hp ht)
  optical hp hh := by
    filter_upwards [w.reg hp, (w.wall hp).cd.continuousAt.eventually (s.optical hp hh)]
      with q r hq
    exact ⟨hq.1.comp q r.cd, r.out (r.grad_comp w.order (hq.1.differentiableAt w.order)) hq.2⟩
  transverse hp hh hz := by
    have r := w.wall hp
    have he := r.signs.2.mpr hz
    obtain ⟨ht, hb⟩ := s.transverse hp hh he
    refine ⟨(w.pos _).mp ht, ?_⟩
    obtain ⟨_, hm, em⟩ := r.metric
    obtain ⟨_, hd, ed⟩ := r.grad_zero w.order he
    obtain ⟨_, ho, eo⟩ := r.grad_comp w.order
      ((s.optical hp hh).self_of_nhds.1.differentiableAt w.order)
    rw [em, smul_bil, pullback, bil_pull, ed, eo, bil_smul_left, bil_smul_right]
    exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg ho hb))

public lemma past (w : WallMap k c c' K y) {v v' : V 4} (s : PastShape c K v)
    (hv : ∀ p, y p = v ↔ p = v')
    (crit : fderiv ℝ c'.Ω v' = 0)
    (hess : ∃ b : ℝ, b < 0 ∧ Coord.hessian c'.g c'.Ω v' = b • c'.g v')
    (sign : ∀ᶠ q in 𝓝 v', 0 ≤ gradUp c.g c.Ω (y q) 0 ↔ 0 ≤ gradUp c'.g c'.Ω q 0) :
    PastShape c' (y ⁻¹' K) v' := by
  have e := (hv _).mpr rfl
  subst v
  refine ⟨w.compact, ?_, ?_, s.vertex, (w.pos _).mp s.time_pos,
    (w.wall s.vertex).signs.2.mp s.Ω_zero, crit, hess, ?_⟩
  · intro p hp hn
    filter_upwards [w.reg hp, (w.wall hp).cd.continuousAt.eventually
      (s.local_iff hp ((hv _).not.mpr hn))] with q r e
    rw [mem_preimage, e, w.nonneg, r.signs.1]
  · exact fun hp hn hz => (w.wall hp).scri w.order hz (s.scri hp ((hv _).not.mpr hn))
  · filter_upwards [w.reg s.vertex, (w.wall s.vertex).cd.continuousAt.eventually
      s.cone_iff, sign] with q r e h
    rw [mem_preimage, e, r.signs.1, h]

end WallMap
end Wall

/-! ## Repainting in a bottom neighborhood -/

/-! ### Test for a radial axis

Fix a possible center for the repaint (relevant only if the center
is high and the leg has the radial axis property w.r.t. it).
Test at a point and its image the sign needed to preserve this property.
It suffices to fix horizontal vectors, and the test is stable at low points. -/

def Test (c : Cap) (K : Set (V 4)) (T : ℝ) (v p q : V 4) (J : Mat 4 4) :=
  (T < v 0 ∧ ∃ R, AxisStar R c K v) → q ∈ K → p ≠ v → c.Ω q = 0 →
    fderiv ℝ c.Ω q (J *ᵥ tx 0 (sp p - sp v)) < 0

def FixesPlane (J : Mat 4 4) := ∀ w : V 4, w 0 = 0 → J *ᵥ w = w

namespace Test
variable {c : Cap} {K : Set (V 4)} {T : ℝ} {v p : V 4} {J : Mat 4 4}

lemma fixed (f : FixesPlane J) : Test c K T v p p J := by
  rintro ⟨_, _, s⟩ hp hn hz
  rw [f _ rfl]
  exact s.radial hp hn hz

lemma stable (f : FixesPlane J) (k : IsCompact K) (t : p 0 ≤ T)
    (d : ContDiffAt ℝ 1 c.Ω p)
    {ι : Type} {l : Filter ι} {x y : ι → V 4} {j : ι → Mat 4 4}
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 p)) (hj : Tendsto j l (𝓝 J)) :
    ∀ᶠ i in l, Test c K T v (x i) (y i) (j i) := by
  by_cases h : T < v 0 ∧ ∃ R, AxisStar R c K v
  swap; · exact Eventually.of_forall fun _ hv => (h hv).elim
  by_cases hp : p ∈ K
  swap; · exact (hy.eventually (k.isClosed.isOpen_compl.mem_nhds hp)).mono fun _ a _ b => (a b).elim
  by_cases hz : c.Ω p = 0
  swap; · exact (hy.eventually (d.continuousAt.eventually_ne hz)).mono fun _ a _ _ _ b => (a b).elim
  have n := fixed f h hp (ne_of_apply_ne (· 0) (t.trans_lt h.1).ne) hz
  have r : Continuous (fun q : V 4 => tx 0 (sp q - sp v)) :=
    continuous_const.tx (continuous_id.sp.sub continuous_const)
  have e := (d.continuousAt_fderiv one_ne_zero).tendsto.comp hy
  have c : Continuous (fun z : (V 4 →L[ℝ] ℝ) × V 4 => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have g := (c.tendsto _).comp (e.prodMk_nhds (hj.matrix_mulVec ((r.tendsto p).comp hx)))
  exact (g.eventually (gt_mem_nhds n)).mono fun _ a _ _ _ _ => a

end Test

/-! ### Effect of a paint -/

structure Paint (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (T : ℝ) (b : V 4)
    (y : V 4 → V 4) (φ : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ (k+1) y
  scale : ContDiff ℝ k φ
  pos (p) : 0 < φ p
  time (p) : 0 < jacmat y p 0 0
  bottom (x) : y (tx 0 x) = tx 0 x ∧ φ (tx 0 x) = 1
  high {p} : T < p 0 → y p = p ∧ φ p = 1
  compact : IsCompact (y ⁻¹' K)
  faces {p} : y p ∈ K → FacesForward (c.g (y p)) (jacmat y p)
  test (p) : Test c K T b p (y p) (jacmat y p)

namespace Paint

variable {k : ℕ∞ω} {c : Cap} {K : Set (V 4)} {y : V 4 → V 4} {φ : V 4 → ℝ}
  {m R T : ℝ} {d : Data} {b : V 4} (r : Paint k c K T b y φ)
include r

lemma slice_mono (x) : StrictMono (fun t => y (tx t x) 0) := by
  apply strictMono_of_hasDerivAt_pos _ (fun t => r.time (tx t x))
  exact fun _ => (hasDerivAt_pi.mp (hasDerivAt_tx_left
    (r.cd.differentiable (by simp) _))) 0

lemma lone {v : V 4} (hv : T < v 0) (p) : y p = v ↔ p = v := by
  constructor
  · rintro rfl
    have e : y (tx (y p 0) (sp p)) = _ := (r.high (p := tx _ _) hv).1
    have h : p 0 = y p 0 := (r.slice_mono (sp p)).injective (by rw [tx_sp, e, tx_zero])
    exact (r.high (h.symm ▸ hv)).1.symm
  · rintro rfl; exact (r.high hv).1

lemma Ω_bottom (x) : (c.pull y φ).Ω (tx 0 x) = c.Ω (tx 0 x) := by
  simp only [Cap.pull, (r.bottom x).1, (r.bottom x).2, one_mul]

variable (hk : 2 ≤ k)
include hk

lemma wall (l : Leg k m R d c K) : WallMap k c (c.pull y φ) K y := by
  have hn := ((by decide : (0 : ℕ∞ω) < 2).trans_le hk).ne'
  refine ⟨hn, r.compact, ?_, ?_, ?_⟩
  · intro p
    rw [← (r.slice_mono (sp p)).le_iff_le (a := 0) (b := p 0), (r.bottom _).1, tx_sp, tx_zero]
  · intro p
    rw [← (r.slice_mono (sp p)).lt_iff_lt (a := 0) (b := p 0), (r.bottom _).1, tx_sp, tx_zero]
  · intro p hp
    have hy := r.cd.continuous.tendsto p
    have v := l.vacuum hp
    have h := (r.faces hp).stable
      (v.self_of_nhds.cd_g.continuousAt.tendsto.comp hy)
      ((r.cd.contDiffAt.jacmat le_rfl).continuousAt.tendsto)
      (hy.eventually v.self_of_nhds.sliced)
    filter_upwards [h, hy.eventually v] with q hq vq
    exact ⟨hq, r.cd.contDiffAt.of_le le_self_add, vq.cd_Ω.differentiableAt hn,
      ⟨_, pow_pos (r.pos q) 2, rfl⟩, φ, r.pos q, r.scale.differentiable hn _, EventuallyEq.refl _ _⟩

omit hk in
lemma unchanged {v : V 4} (hv : T < v 0) :
    (∀ᶠ p in 𝓝 v, y p = p ∧ φ p = 1) ∧
      ((c.pull y φ).g =ᶠ[𝓝 v] c.g) ∧ ((c.pull y φ).Ω =ᶠ[𝓝 v] c.Ω) := by
  have high : ∀ᶠ p in 𝓝 v, y p = p ∧ φ p = 1 :=
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hv)).mono fun _ => r.high
  have hg : (c.pull y φ).g =ᶠ[𝓝 v] c.g := by
    have e : pullback y c.g =ᶠ[𝓝 v] c.g := by
      simpa only [pullback_id] using pullback_congr (f := y) (f' := id) (high.mono fun _ h => h.1) c.g
    filter_upwards [e, high] with q h h'
    simp only [Cap.pull, h, h'.2, one_pow, one_smul]
  have ho : (c.pull y φ).Ω =ᶠ[𝓝 v] c.Ω := high.mono fun _ h => by
    simp only [Cap.pull, h.1, h.2, one_mul]
  exact ⟨high, hg, ho⟩

lemma star (hb : T < b 0) (l : Leg k m R d c K) (s : AxisStar R c K b) :
    AxisStar R (c.pull y φ) (y ⁻¹' K) b where
  range := s.range
  timelike := by rw [(r.unchanged hb).2.1.eq_of_nhds]; exact s.timelike
  radial {p} hp hn hz := by
    have w := r.wall hk l
    have e := (w.wall hp).signs.2.mpr hz
    obtain ⟨_, ha, d⟩ := (w.wall hp).df_zero w.order e
    rw [d]
    exact mul_neg_of_pos_of_neg ha (r.test p ⟨hb, R, s⟩ hp hn e)

lemma past_wall {v : V 4} (hv : T < v 0) (l : Past k m R d c K v) :
    PastShape (c.pull y φ) (y ⁻¹' K) v := by
  obtain ⟨high, hg, ho⟩ := r.unchanged hv
  refine (r.wall hk l.toLeg).past l.toPastShape (r.lone hv) (ho.fderiv_eq.trans l.crit) ?_ ?_
  · rw [hg.eq_of_nhds]
    simpa only [hessian, christ_congr hg, ho.pd_eq, (ho.pd _).pd_eq] using l.hess
  · filter_upwards [high, hg, ho.eventuallyEq_nhds] with q h hq e
    rw [h.1, grad_congr _ e]
    simp only [gradUp, hq]

variable [SecondAPI]

lemma data (l : Leg k m R d c K) {x} (hx : tx 0 x ∈ K) :
    ∀ᶠ z in 𝓝 x, c.Ω (tx 0 z) ≠ 0 →
      sliceData (c.pull y φ).physical 0 z = sliceData c.physical 0 z := by
  filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually (l.vacuum hx)]
    with z v hz
  rw [sliceData_congr (c.pull_physical_eventually y (Eventually.of_forall fun p => (r.pos p).ne'))]
  have s := (v.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk)).toRegular
  exact sliceData_pullback (s.physical_isMetricAt hz) (s.physical_sliced hz)
    (r.cd.contDiffAt.of_le (hk.trans le_self_add))
    (Eventually.of_forall fun _ => (r.bottom _).1) (r.time _)

variable [CurvatureAPI]

lemma leg (l : Leg k m R d c K) : Leg k m R d (c.pull y φ) (y ⁻¹' K) where
  vacuum hp := by
    filter_upwards [(r.wall hk l).reg hp, r.cd.continuous.continuousAt.eventually (l.vacuum hp)]
      with q w v using
      v.pull hk r.cd.contDiffAt w.faces.det_ne r.scale.contDiffAt (r.pos q).ne' w.sliced
  mass := l.mass
  radius := l.radius
  inner hx hr := by
    rw [mem_preimage, (r.bottom _).1] at hx
    filter_upwards [r.data hk l hx, l.inner hx hr] with z hd hi
    rw [r.Ω_bottom, hd (hi.1.trans_ne one_ne_zero)]
    exact hi
  outer hx hr := by
    rw [mem_preimage, (r.bottom _).1] at hx
    filter_upwards [r.data hk l hx, l.outer hx hr] with z hd ho
    rw [r.Ω_bottom]
    exact ⟨ho.1, fun hn => (hd hn).trans (ho.2 hn)⟩

lemma past {v : V 4} (hv : T < v 0) (l : Past k m R d c K v) :
    Past k m R d (c.pull y φ) (y ⁻¹' K) v where
  toLeg := r.leg hk l.toLeg
  toPastShape := r.past_wall hk hv l
  bottom {x} := by rw [mem_preimage, (r.bottom _).1, l.bottom]

lemma future {α a h} (l : Future k m R d α a c K h) :
    Future k m R d α a (c.pull y φ) (y ⁻¹' K) (h ∘ y) where
  toLeg := r.leg hk l.toLeg
  toFutureShape := (r.wall hk l.toLeg).future l.toFutureShape
  bottom {x} := by rw [mem_preimage, (r.bottom _).1, l.bottom]
  band hu hv := (l.band hu hv).mono fun z hz => by rw [Function.comp_apply, (r.bottom _).1, hz]
  off_band {x} := by rw [mem_preimage, Function.comp_apply, (r.bottom _).1]; exact l.off_band
  outer_α := l.outer_α

end Paint

/-! ### Extending a collar change of coordinates

A direct splice at small times could spoil temporal gauge on the
transition. Instead, clamp the time argument in the **displacement**
to be very small, with derivative between zero and one. The limit
Jacobians are then triangular. The spatial-spacetime cutoff stays
fixed during this argument.
-/

namespace Collar

open intervalIntegral in
lemma clamp {δ : ℝ} (hd : 0 < δ) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ =ᶠ[𝓝 0] id ∧
      ∀ t, |τ t| ≤ δ ∧ deriv τ t ∈ Icc 0 1 := by
  obtain ⟨χ, hχ, hb, h1, hs⟩ := cutoff (K := {(0 : ℝ)}) (P := fun t => |t| < δ)
    isCompact_singleton (by
      rintro _ rfl
      exact continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa)))
  let τ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, χ s
  have h := hχ.continuous
  have g t : HasDerivAt τ (χ t) t := integral_hasDerivAt_right
    (h.intervalIntegrable ..) (h.stronglyMeasurableAtFilter ..) h.continuousAt
  have e : deriv τ = χ := funext fun _ => (g _).deriv
  refine ⟨τ, contDiff_infty_iff_deriv.mpr ⟨fun t => (g t).differentiableAt, e.symm ▸ hχ⟩,
    ?_, fun t => ⟨?_, by rw [e]; exact hb t⟩⟩
  · obtain ⟨a, ha, he⟩ := Metric.mem_nhds_iff.mp (h1 0 rfl)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) ha] with t ht
    have he' : EqOn χ (fun _ => 1) (uIcc 0 t) := fun _ hu =>
      he ((convex_ball ..).ordConnected.uIcc_subset (Metric.mem_ball_self ha) ht hu)
    rw [show τ t = _ from integral_congr he', integral_const, sub_zero, smul_eq_mul, mul_one]
    rfl
  · have b (s) : |τ s| ≤ |s| := by
      have hn : ∀ x ∈ uIoc 0 s, ‖χ x‖ ≤ 1 := fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2
      simpa [τ] using norm_integral_le_of_norm_le_const hn
    have tail (s) (bd : |s| = δ) (hge : ∀ x ∈ uIcc s t, δ ≤ |x|) : |τ t| ≤ δ := by
      have hz : EqOn χ (fun _ => 0) (uIcc s t) := fun x hx =>
        ((hs x).resolve_left (hge x hx).not_gt).self_of_nhds
      dsimp only [τ]
      rw [← integral_add_adjacent_intervals (h.intervalIntegrable 0 s) (h.intervalIntegrable s t),
        integral_congr hz, integral_zero, add_zero]
      exact (b s).trans_eq bd
    rcases le_total δ t with ht | ht
    · exact tail δ (abs_of_pos hd) (by
        rw [uIcc_of_le ht]; exact fun x hx => hx.1.trans (le_abs_self _))
    rcases le_total t (-δ) with hs | hs
    · exact tail (-δ) (by rw [abs_neg, abs_of_pos hd]) (by
        rw [uIcc_of_ge hs]; exact fun x hx => (show δ ≤ -x by simpa using neg_le_neg hx.2).trans (neg_le_abs x))
    exact (b t).trans (abs_le.mpr ⟨hs, ht⟩)

section Model

/-- Jacobian if substituting a scalar time argument with value `t` and slope `a`. -/
def J (F : V 4 × ℝ → V 4) (p : V 4) (t a : ℝ) : Mat 4 4 :=
  LinearMap.toMatrix' <|
    (fderiv ℝ F (p, t)).toLinearMap.comp (LinearMap.id.prod (a • LinearMap.proj 0))

variable {F : V 4 × ℝ → V 4} {p : V 4} {t : ℝ}

lemma J_apply (a i j) :
    J F p t a i j = fderiv ℝ F (p, t) (Pi.single j 1, a * (Pi.single j 1 : V 4) 0) i := by
  rw [J, LinearMap.toMatrix'_apply]; rfl

lemma jac {τ : ℝ → ℝ} (hd : DifferentiableAt ℝ F (p, τ (p 0))) (hτ : DifferentiableAt ℝ τ (p 0)) :
    jacmat (fun q => F (q, τ (q 0))) p = J F p (τ (p 0)) (deriv τ (p 0)) := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) 0 p
  have ht := hτ.hasDerivAt.hasFDerivAt.comp p hx
  have hp := (hasFDerivAt_id p).prodMk ht
  have h := hd.hasFDerivAt.comp p hp
  ext i j
  rw [J_apply, jacmat_apply, pd]
  rw [show fderiv ℝ (fun q => F (q, τ (q 0))) p = _ from h.fderiv]
  rw [mul_comm (deriv τ _)]
  rfl

lemma tri (hd : DifferentiableAt ℝ F (p, 0)) (hfix : ∀ q, F (q, 0) = q)
    {w : V 4} (hw : HasDerivAt (fun s => F (p, s)) w 0)
    (a) (ha : 0 < 1 + a * w 0) {g} (hg : Sliced g) :
    0 < J F p 0 a 0 0 ∧ FacesForward g (J F p 0 a) ∧ FixesPlane (J F p 0 a) := by
  have dx (v) : fderiv ℝ F (p, 0) (v, 0) = v := by
    have hp := (hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (0 : ℝ) p)
    have h := hd.hasFDerivAt.comp p hp
    rw [show F ∘ (fun q => (id q, 0)) = @id (V 4) from funext hfix] at h
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id p)) v
  have dt : fderiv ℝ F (p, 0) (0, 1) = w :=
    (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id _))).unique hw
  have e (v) : J F p 0 a *ᵥ v = v + (a * v 0) • w := by
    rw [J, LinearMap.toMatrix'_mulVec]
    change fderiv ℝ F (p, 0) (v, a * v 0) = _
    rw [show (v, a * v 0) = (v, 0) + (a * v 0) • ((0 : V 4), (1 : ℝ)) by simp,
      map_add, map_smul, dx, dt]
  have tm (v) : (J F p 0 a *ᵥ v) 0 = (1 + a * w 0) * v 0 := by
    rw [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_right_comm, add_mul, one_mul]
  refine ⟨?_, ?_, fun v hv => by rw [e, hv, mul_zero, zero_smul, add_zero]⟩
  · have h := tm (Pi.single 0 1)
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_same, mul_one] at h
    exact h.symm ▸ ha
  · refine FacesForward.horizontal hg ?_ ha tm
    rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff]
    intro v h
    have hv : v 0 = 0 := (mul_eq_zero.mp ((tm v).symm.trans (congrFun h 0))).resolve_left ha.ne'
    rwa [e, hv, mul_zero, zero_smul, add_zero] at h

variable {k : ℕ∞ω} {c : Cap} {K : Set (V 4)} {T : ℝ} {b : V 4}

def ok (k : ℕ∞ω) (c : Cap) (K : Set (V 4)) (T : ℝ) (b : V 4)
    (F : V 4 × ℝ → V 4) (p : V 4) (t a : ℝ) : Prop :=
  ContDiffAt ℝ (k+1) F (p, t) ∧
    0 < J F p t a 0 0 ∧ FacesForward (c.g (F (p, t))) (J F p t a) ∧
    Test c K T b p (F (p, t)) (J F p t a)

lemma nearby {a : ℝ} (hd : ∀ᶠ z in 𝓝 (p, t), ContDiffAt ℝ (k+1) F z)
    (hk : IsCompact K) (hv : c.Vacuum 1 p) (ht : p 0 ≤ T) (hf : F (p, t) = p)
    (h : 0 < J F p t a 0 0 ∧ FacesForward (c.g p) (J F p t a) ∧ FixesPlane (J F p t a)) :
    ∀ᶠ z in 𝓝 (t, p, a), ok k c K T b F z.2.1 z.1 z.2.2 := by
  have d := hd.self_of_nhds
  have hp : ContinuousAt (fun z => (z.2.1, z.1)) (t, p, a) :=
    continuousAt_id.snd.fst.prodMk_nhds continuousAt_id.fst
  have j : ContinuousAt (fun z => J F z.2.1 z.1 z.2.2) (t, p, a) := by
    rw [continuousAt_matrix]
    intro i j
    simp only [J_apply]
    refine (continuous_apply i).continuousAt.comp ?_
    exact ((d.continuousAt_fderiv (by simp)).comp (x := (t, p, a)) (f := _) hp).clm_apply
      (continuousAt_const.prodMk (continuousAt_id.snd.snd.mul continuousAt_const))
  have f := d.continuousAt.tendsto.comp hp.tendsto
  rw [hf] at f
  have x := continuous_snd.fst.tendsto (t, p, a)
  have stable := h.2.1.stable (hv.cd_g.continuousAt.tendsto.comp f) j.tendsto
    (f.eventually hv.sliced)
  exact (hp.tendsto.eventually hd).and <|
    ((j.matrix_elem 0 0).tendsto.eventually (lt_mem_nhds h.1)).and
      (stable.and (Test.stable h.2.2 hk ht hv.cd_Ω x f j.tendsto))

lemma uniform {S : Set (V 4)} (hS : IsCompact S)
    (h : ∀ p ∈ S, ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ᶠ z in 𝓝 ((0 : ℝ), p, a), ok k c K T b F z.2.1 z.1 z.2.2) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ =ᶠ[𝓝 0] id ∧
      ∀ p ∈ S, ok k c K T b F p (τ (p 0)) (deriv τ (p 0)) := by
  have n : ∀ᶠ t in 𝓝 0, ∀ z ∈ S ×ˢ Icc 0 1, ok k c K T b F z.1 t z.2 :=
    tube (hS.prod isCompact_Icc) fun ⟨p, a⟩ ⟨hp, ha⟩ => by
      rw [← nhds_prod_eq]; exact h p hp a ha
  obtain ⟨δ, hd, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  obtain ⟨τ, ht, h0, hb⟩ := clamp hd
  refine ⟨τ, ht, h0, fun p hp => hn (a := τ (p 0)) ?_ (_, _) ⟨hp, (hb _).2⟩⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (hb _).1

end Model

section Extend

variable {k : ℕ∞ω} {c : Cap} {K : Set (V 4)} {T : ℝ} {Y : V 4 → V 4} {Φ : V 4 → ℝ}
  {B : Set (V 3)}

/-- A neighborhood to be used in pasting; the local map will be queried
near `tx 0 (sp p)` and the scale at `p`. -/
structure Room (k : ℕ∞ω) (c : Cap) (T : ℝ) (Y : V 4 → V 4) (Φ : V 4 → ℝ) (p : V 4)
    : Prop where
  vacuum : c.Vacuum k p
  time : p 0 ≤ T
  bottom : Y (tx 0 (sp p)) = tx 0 (sp p)
  scale : Φ (tx 0 (sp p)) = 1
  cd : ∀ᶠ q in 𝓝 (tx 0 (sp p)), ContDiffAt ℝ (k+1) Y q
  pos : 0 < jacmat Y (tx 0 (sp p)) 0 0
  reg : ContDiffAt ℝ k Φ p
  positive : 0 < Φ p

lemma convex {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 0 < b) : 0 < 1 + a * (b - 1) := by
  rcases ha.1.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]; exact one_pos
  rw [mul_sub, mul_one, add_sub_left_comm]
  exact add_pos_of_pos_of_nonneg (mul_pos h hb) (sub_nonneg.mpr ha.2)

def displace (Y : V 4 → V 4) (χ : V 4 → ℝ) (z : V 4 × ℝ) : V 4 :=
  z.1 + χ z.1 • (Y (tx z.2 (sp z.1)) - tx z.2 (sp z.1))

lemma Room.ok (hk : 2 ≤ k) (hk' : IsCompact K) (b : V 4)
    {p : V 4} {χ} (r : Room k c T Y Φ p) (hc : ContDiff ℝ (k+1) χ)
    (hb : χ p ∈ Icc 0 1) (hf : ∀ q, displace Y χ (q, 0) = q)
    (a) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), p, a), ok k c K T b (displace Y χ) z.2.1 z.1 z.2.2 := by
  have cd : ∀ᶠ z in 𝓝 (p, 0), ContDiffAt ℝ (k+1) (displace Y χ) z := by
    have d z : ContDiffAt ℝ (k+1) (fun v : V 4 × ℝ => tx v.2 (sp v.1)) z :=
      contDiffAt_id.snd.tx contDiffAt_id.fst.sp
    filter_upwards [(d (p, 0)).continuousAt.eventually r.cd] with z hz
    exact contDiffAt_id.fst.add ((hc.contDiffAt.comp _ contDiffAt_id.fst).smul
      ((hz.comp z (d z)).sub (d z)))
  apply nearby cd hk' (r.vacuum.of_le ((by decide : (1 : ℕ∞ω) ≤ 2).trans hk)) r.time (hf p)
  have dy := hasDerivAt_tx_left (r.cd.self_of_nhds.differentiableAt (by simp))
  have dx := hasDerivAt_tx_left (x := sp p) (t := 0) differentiableAt_id
  have dw := ((dy.sub dx).const_smul (χ p)).const_add p
  apply tri (cd.self_of_nhds.differentiableAt (by simp)) hf dw a _ r.vacuum.sliced.self_of_nhds
  rw [pd_id, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_eq_same, ← mul_assoc]
  exact convex ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩ r.pos

lemma extend_room (center : V 4) (low : 2 ≤ k)
    (hk : k ≤ ∞) (hK : IsCompact K) (hs : ∀ p ∈ K, Sliced (c.g p))
    (hB : IsCompact B) (hr : ∀ x ∈ B, ∀ᶠ p in 𝓝 (tx 0 x), Room k c T Y Φ p) :
    ∃ y φ, Paint k c K T center y φ ∧
      ∀ x ∈ B, y =ᶠ[𝓝 (tx 0 x)] Y ∧ φ =ᶠ[𝓝 (tx 0 x)] Φ := by
  have hk' : k+1 ≤ ∞ := by simpa using add_le_add_left hk 1
  have b := hB.image ((continuous_const (y := (0 : ℝ))).tx continuous_id')
  obtain ⟨S, ⟨n, hS⟩, g⟩ := b.nhdsSet_basis_isCompact.mem_iff.mp
    (a := {p | Room k c T Y Φ p} ∈ 𝓝ˢ _)
    (mem_nhdsSet_iff_forall.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hr x hx))
  have r : ∀ {p}, p ∈ S → Room k c T Y Φ p := fun {_} hp => g hp
  obtain ⟨χ, hc, hb, h1, h0⟩ := cutoff b (P := (· ∈ S)) (mem_nhdsSet_iff_forall.mp n)
  have hf p : displace Y χ (p, 0) = p := by
    rcases h0 p with h | h
    · rw [displace, (r h).bottom, sub_self, smul_zero, add_zero]
    · rw [displace, h.self_of_nhds, zero_smul, add_zero]
  obtain ⟨τ, ht, hτ, ho⟩ := uniform hS fun p hp =>
    (r hp).ok low hK center (hc.of_le hk') (hb p) hf
  let y p := displace Y χ (p, τ (p 0))
  let φ p := 1 + χ p * (Φ p - 1)
  have out {p} (hp : p ∉ S) : y =ᶠ[𝓝 p] id ∧ φ =ᶠ[𝓝 p] fun _ => 1 :=
    eventually_and.mp <| ((h0 p).resolve_left hp).mono fun q h => by
      simp [y, φ, displace, h]
  have cd : ContDiff ℝ (k+1) y := contDiff_iff_contDiffAt.mpr fun p => by
    by_cases hp : p ∈ S
    · exact (ho p hp).1.comp p (contDiffAt_id.prodMk
        ((ht.of_le hk').contDiffAt.comp p (contDiff_apply ℝ ℝ 0).contDiffAt))
    · exact contDiffAt_id.congr_of_eventuallyEq (out hp).1
  have good p : 0 < jacmat y p 0 0 ∧ (y p ∈ K → FacesForward (c.g (y p)) (jacmat y p)) ∧
      Test c K T center p (y p) (jacmat y p) := by
    by_cases hp : p ∈ S
    · have o := ho p hp
      have e : jacmat y p = _ := jac (o.1.differentiableAt (by simp)) (ht.differentiable (by simp) _)
      rw [e]; exact ⟨o.2.1, fun _ => o.2.2.1, o.2.2.2⟩
    · rw [(out hp).1.jacmat_eq, jacmat_id, (out hp).1.eq_of_nhds]
      exact ⟨by simp, fun h => FacesForward.one (hs _ h), Test.fixed fun _ _ => Matrix.one_mulVec _⟩
  refine ⟨y, φ, ⟨cd, ?_, ?_, fun p => (good p).1, ?_, ?_, ?_, (good _).2.1, fun p => (good p).2.2⟩, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ S
    · exact contDiffAt_const.add ((hc.of_le hk).contDiffAt.mul ((r hp).reg.sub contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (out hp).2
  · intro p
    by_cases hp : p ∈ S
    · exact convex (hb p) (r hp).positive
    · rw [(out hp).2.eq_of_nhds]; exact one_pos
  · intro x
    refine ⟨by simp only [y, tx_zero, hτ.eq_of_nhds, id_eq, hf], ?_⟩
    by_cases hp : tx 0 x ∈ S
    · have e := (r hp).scale
      rw [sp_tx] at e
      simp [φ, e]
    · exact (out hp).2.eq_of_nhds
  · intro p hp
    obtain ⟨hy, he⟩ := out (fun h => hp.not_ge (r h).time)
    exact ⟨hy.eq_of_nhds, he.eq_of_nhds⟩
  · refine (hS.union hK).of_isClosed_subset (hK.isClosed.preimage cd.continuous) ?_
    intro p hp
    by_cases h : p ∈ S
    · exact .inl h
    rw [mem_preimage, (out h).1.eq_of_nhds] at hp
    exact .inr hp
  · intro x hx
    have h : Tendsto (fun p : V 4 => p 0) (𝓝 (tx 0 x)) (𝓝 0) := (continuous_apply 0).tendsto _
    apply eventually_and.mp
    filter_upwards [h1 _ ⟨x, hx, rfl⟩, h.eventually hτ] with p hp ht
    simp [y, φ, displace, hp, ht]

lemma extend (center : V 4) (low : 2 ≤ k)
    (hk : k ≤ ∞) (hK : IsCompact K) (hv : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, c.Vacuum k q)
    (ht : 0 < T) (hB : IsCompact B) (hb : ∀ x ∈ B, tx 0 x ∈ K)
    (h0 : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, Y (tx 0 z) = tx 0 z ∧ Φ (tx 0 z) = 1)
    (h : ∀ x ∈ B, ∀ᶠ p in 𝓝 (tx 0 x),
      ContDiffAt ℝ (k+1) Y p ∧ 0 < jacmat Y p 0 0 ∧ ContDiffAt ℝ k Φ p) :
    ∃ y φ, Paint k c K T center y φ ∧
      ∀ x ∈ B, ∀ᶠ p in 𝓝 (tx 0 x),
        (c.pull y φ).g p = (c.pull Y Φ).g p ∧ (c.pull y φ).Ω p = (c.pull Y Φ).Ω p := by
  have hr x (hx : x ∈ B) : ∀ᶠ p in 𝓝 (tx 0 x), Room k c T Y Φ p := by
    have hs : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by simpa using continuous_id.sp.tendsto (tx 0 x)
    have hu : Tendsto (fun p : V 4 => p 0) (𝓝 (tx 0 x)) (𝓝 0) := (continuous_apply _).tendsto _
    have hφ : 0 < Φ (tx 0 x) := (h0 x hx).self_of_nhds.2.symm ▸ one_pos
    have g := h x hx
    have ht' := ((continuous_const.tx continuous_id).tendsto x (f := tx 0)).comp hs
    filter_upwards [hv _ (hb x hx), hu.eventually (ge_mem_nhds ht), hs.eventually (h0 x hx),
      ht'.eventually (eventually_eventually_nhds.mpr g), g,
      g.self_of_nhds.2.2.continuousAt.eventually (lt_mem_nhds hφ)] with p v t b d hp e
    exact ⟨v, t, b.1, b.2, d.mono (fun _ => And.left), d.self_of_nhds.2.1, hp.2.2, e⟩
  obtain ⟨y, φ, r, e⟩ := extend_room center low hk hK
    (fun p hp => (hv p hp).self_of_nhds.sliced.self_of_nhds) hB hr
  refine ⟨y, φ, r, fun x hx => ?_⟩
  obtain ⟨hy, hφ⟩ := e x hx
  filter_upwards [hy, hφ, pullback_congr hy c.g] with p h1 h2 h3
  simp only [Cap.pull, h1, h2, h3, and_self]

end Extend
end Collar

/-! ## Aligning the collars

Apply Cartan recoloring to a target on a disjoint union: the chamber
with scale one, and the static edge.
-/

@[expose] public def shelf (R : ℝ) := {x : V 3 | R ≤ rad x ∧ rad x ≤ 10 * R}

public lemma compact_shelf (R : ℝ) : IsCompact (shelf R) :=
  (isCompact_rad_le _).inter_left (isClosed_le continuous_const continuous_rad)

variable {k : ℕ∞ω} {m R : ℝ} {c : Cap} {K : Set (V 4)} {d : Data}

public lemma Leg.static (l : Leg k m R d c K) {x} (hx : R ≤ rad x) :
    Static.Outer m x := ⟨l.mass, l.radius.trans_le hx⟩

public lemma Past.shelf_mem {v} (l : Past k m R d c K v) {x} (hx : x ∈ shelf R) :
    tx 0 x ∈ K := l.bottom.mpr hx.2

public lemma Future.shelf_mem {α a h} (l : Future k m R d α a c K h) {x} (hx : x ∈ shelf R) :
    tx 0 x ∈ K := l.bottom.mpr ⟨hx.2, l.nonneg.trans (l.outer_α hx.1).le⟩

public lemma Leg.dense_bottom [EdgeAPI] (l : Leg k m R d c K) {x} (hx : tx 0 x ∈ K) :
    ∀ᶠ y in 𝓝 x, y ∈ closure {z | c.Ω (tx 0 z) ≠ 0} := by
  rcases le_total (rad x) R with h | h
  · exact (l.inner hx h).mono fun _ e => subset_closure (e.1.trans_ne one_ne_zero)
  have hz : ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = 0 ↔ rad y = 10 * R := by
    filter_upwards [l.outer hx h, (l.static h).eventually] with y e hy
    rw [e.1, EdgeAPI.zero_bottom l.radius hy]
  filter_upwards [(l.static h).eventually, eventually_eventually_nhds.mpr hz] with y hy e
  by_cases he : c.Ω (tx 0 y) = 0
  · have ht : Tendsto (fun r : ℝ => r • y) (𝓝[>] 1) (𝓝 y) := by
      simpa using ((continuous_id.smul continuous_const).tendsto (1 : ℝ)
        (f := fun r => r • y)).mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [ht.eventually e, self_mem_nhdsWithin] with r hr h
    have h1 : 1 < r := h
    refine hr.not.mpr ?_
    rw [← e.self_of_nhds.mp he, rad_smul, abs_of_pos (zero_lt_one.trans h1)]
    exact (lt_mul_of_one_lt_left hy.rad_pos h1).ne'
  · exact subset_closure he

namespace Match

structure Target (k : ℕ∞ω) (c c' : Cap) (x : V 3) : Prop where
  vacuum : ∀ᶠ p in 𝓝 (tx 0 x), c'.Vacuum (k+6) p
  data : ∀ᶠ z in 𝓝 x, c.Ω (tx 0 z) = c'.Ω (tx 0 z) ∧
    (c.Ω (tx 0 z) ≠ 0 → sliceData c.physical 0 z = sliceData c'.physical 0 z)

def Same (c c' : Cap) (x : V 3) :=
  ∀ᶠ p in 𝓝 (tx 0 x), c.g p = c'.g p ∧ c.Ω p = c'.Ω p ∧ c.d p = c'.d p

lemma Target.congr [SecondAPI] {c₁ c₂ : Cap} {x}
    (h : Target k c c₁ x) (e : Same c₂ c₁ x) : Target k c c₂ x := by
  obtain ⟨eg, eo, ed⟩ :
      c₂.g =ᶠ[𝓝 (tx 0 x)] c₁.g ∧ c₂.Ω =ᶠ[𝓝 (tx 0 x)] c₁.Ω ∧ c₂.d =ᶠ[𝓝 (tx 0 x)] c₁.d := by
    simpa only [Same, EventuallyEq, eventually_and] using e
  constructor
  · filter_upwards [h.vacuum, eg.eventuallyEq_nhds, eo.eventuallyEq_nhds, ed.eventuallyEq_nhds]
      with p v g o d using v.congr g o d
  · have ht : ContinuousAt (tx 0) x := continuousAt_const.tx continuousAt_id
    filter_upwards [h.data, ht.eventually eo,
      ht.eventually (Cap.physical_congr eg eo).eventuallyEq_nhds] with z h e he
    rw [e, sliceData_congr he]; exact h

lemma paste (c₁ c₂ : Cap) {A B : Set (V 3)}
    (ha : IsClosed A) (hb : IsClosed B) (h : A ⊆ Bᶜ) :
    ∃ c', (∀ x ∈ A, Same c' c₁ x) ∧ ∀ x ∈ B, Same c' c₂ x := by
  classical
  obtain ⟨U, hu, hau, hub⟩ := normal_exists_closure_subset ha hb.isOpen_compl h
  let cp := fun p : V 4 => if sp p ∈ U then c₁ else c₂
  have hs x : Tendsto sp (𝓝 (tx 0 x)) (𝓝 (x : V 3)) := by simpa using continuous_id.sp.tendsto (tx 0 x)
  refine ⟨⟨fun p => (cp p).g p, fun p => (cp p).Ω p, fun p => (cp p).d p⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [(hs x).eventually (hu.eventually_mem (hau hx))] with p hp
    simp [cp, hp]
  · have n : ∀ᶠ z in 𝓝 x, z ∉ U := not_frequently.mp
      fun h => hub (mem_closure_iff_frequently.mpr h) hx
    filter_upwards [(hs x).eventually n] with p hp
    simp [cp, hp]

variable {S : Set (V 3)} {g : V 4 → Mat 4 4} {T : ℝ}

@[expose] public def unitCap (g : V 4 → Mat 4 4) : Cap := ⟨g, fun _ => 1, riemann g⟩

public lemma unit_phys : (unitCap g).physical = g := by
  funext; simp [unitCap, Cap.physical]

public lemma unit_vacuum {p} {j : ℕ∞ω}
    (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ j g q ∧ Sliced (g q) ∧ ricci g q = 0)
    (hle : k + 2 ≤ j) : (unitCap g).Vacuum k p := by
  have hs := h.mono fun _ e => e.2.1
  have gg : IsMetricAt j g p := ⟨h.self_of_nhds.1,
    hs.mono fun _ e => e.isSymm, hs.self_of_nhds.det_ne⟩
  refine ⟨⟨h.self_of_nhds.1.of_le (le_self_add.trans hle), contDiffAt_const,
    gg.riemann_contDiffAt hle, hs,
    Eventually.of_forall fun _ => subset_closure one_ne_zero, ?_⟩, ?_⟩
  · refine Eventually.of_forall fun _ _ => ?_
    rw [unit_phys, defect_zero]
    exact (one_smul ℝ _).symm
  · rw [unit_phys]; exact h.mono fun _ e _ => e.2.2

lemma chamber (l : Leg (k+10) m R d c K) (ch : Chamber (k+10) R d K S g)
    {x} (hx : x ∈ S) : Target k c (unitCap g) x := by
  constructor
  · filter_upwards [eventually_eventually_nhds.mpr (ch.vacuum hx)] with p h
    exact unit_vacuum h (by rw [add_assoc]; exact add_le_add_right (by decide) k)
  · obtain ⟨h1, h2⟩ := ch.inner hx
    rw [unit_phys]
    filter_upwards [ch.data hx, l.inner h1 h2.le] with z hz hi
    exact ⟨hi.1, fun _ => hi.2.trans hz.symm⟩

variable [EdgeAPI] [SecondAPI] [Cartan.RecolorAPI]

lemma obtain_paint (center : V 4) (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (l : Leg (k+10) m R d c K) (hK : IsCompact K) (hs : ∀ x ∈ shelf R, tx 0 x ∈ K)
    (ch : Chamber (k+10) R d K S g) (ht : 0 < T) :
    ∃ y φ, Paint k c K T center y φ ∧ Aligned m R (c.pull y φ) ∧ Matches S g (c.pull y φ) := by
  have br := compact_shelf R
  obtain ⟨c', he, hf⟩ := paste (unitCap g) (edge m R) ch.compact.isClosed br.isClosed
    (fun _ hx hy => (ch.inner hx).2.not_ge hy.1)
  have b := ch.compact.union br
  have hb : ∀ x ∈ S ∪ shelf R, tx 0 x ∈ K :=
    fun x hx => hx.elim (fun h => (ch.inner h).1) (hs x)
  have tar : ∀ x ∈ S ∪ shelf R, Target k c c' x := by
    rintro x (h | h)
    · exact (chamber l ch h).congr (he x h)
    · refine Target.congr ⟨?_, l.outer (hs x h) h.1⟩ (hf x h)
      have hle : k+6 ≤ ∞ := (add_le_add_left hk' 6).trans (by decide)
      exact (EdgeAPI.vacuum_bottom l.radius (l.static h.1) h.2).mono fun _ v => v.of_le hle
  obtain ⟨Y, Φ, h⟩ := Cartan.recolor hk hk' b
    (fun x hx => (l.of_le (show k+6 ≤ k+10 from add_le_add_right (by decide) k)).vacuum (hb x hx))
    (fun x hx => (tar x hx).vacuum) (fun x hx => l.dense_bottom (hb x hx))
    (fun x hx => (tar x hx).data.mono fun _ => And.left)
    (fun x hx => (tar x hx).data.mono fun _ => And.right)
  obtain ⟨y, φ, r, e⟩ := Collar.extend center hk hk' hK (fun _ => (l.of_le le_self_add).vacuum)
    ht b hb (fun x hx => (h x hx).1)
    (fun x hx => (h x hx).2.mono fun _ w => ⟨w.1, w.2.1, w.2.2.1.of_le le_self_add⟩)
  have same (x) (hx : x ∈ S ∪ shelf R) (c'' : Cap) (hc : Same c' c'' x) :
      ∀ᶠ p in 𝓝 (tx 0 x), (c.pull y φ).g p = c''.g p ∧ (c.pull y φ).Ω p = c''.Ω p := by
    filter_upwards [e x hx, (h x hx).2, hc] with p e hh ec
    rw [e.1, e.2, hh.2.2.2.1, hh.2.2.2.2.1]
    exact ⟨ec.1, ec.2.1⟩
  exact ⟨y, φ, r,
    fun _ ha hb => same _ (.inr ⟨ha, hb⟩) _ (hf _ ⟨ha, hb⟩),
    fun x hx => same x (.inl hx) _ (he x hx)⟩

end Match

public theorem makeRecolor [EdgeAPI] [SecondAPI] [CurvatureAPI] [Cartan.RecolorAPI] :
    Recolor where
  past hk hk' := fun l ch => by
    obtain ⟨_, _, r, ha, hm⟩ := Match.obtain_paint 0 hk hk' l.toLeg l.compact (fun _ => l.shelf_mem)
      ch (half_pos l.time_pos)
    exact ⟨_, _, _, r.past hk (half_lt_self l.time_pos) (l.of_le le_self_add), ha, hm⟩
  future hk hk' := fun l ch => by
    obtain ⟨_, _, r, ha, hm⟩ := Match.obtain_paint 0 hk hk' l.toLeg l.compact (fun _ => l.shelf_mem)
      ch one_pos
    exact ⟨_, _, _, r.future hk (l.of_le le_self_add), ha, hm⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makeRecolor

/-! ## Preparing normalized legs -/

@[expose] public def Normalized (m R : ℝ) (c : Cap) (K : Set (V 4)) : Prop :=
  Aligned m R c ∧ ∀ x, tx 0 x ∈ K → rad x ≤ R → ∀ᶠ p in 𝓝 (tx 0 x), c.Ω p = 1

public lemma compact_bottom (h : IsCompact K) : IsCompact (tx 0 ⁻¹' K) :=
  (h.image continuous_id.sp).of_isClosed_subset
    (h.isClosed.preimage (continuous_const.tx continuous_id))
    fun x hx => ⟨tx 0 x, hx, sp_tx ..⟩

namespace Normalize

variable {T : ℝ}

noncomputable def scale (R : ℝ) (c : Cap) (p : V 4) : ℝ :=
  if rad (sp p) < R then (c.Ω p)⁻¹ else 1

lemma scale_germs [EdgeAPI] (l : Leg k m R d c K) (ha : Aligned m R c)
    {x : V 3} (hx : tx 0 x ∈ K) :
    (∀ᶠ z in 𝓝 x, scale R c (tx 0 z) = 1) ∧
    (∀ᶠ p in 𝓝 (tx 0 x), ContDiffAt ℝ k (scale R c) p) ∧
    (R ≤ rad x → ∀ᶠ p in 𝓝 (tx 0 x), scale R c p = 1) ∧
    (rad x ≤ R → ∀ᶠ p in 𝓝 (tx 0 x), scale R c p * c.Ω p = 1) := by
  have ht : Tendsto (tx 0) (𝓝 x) (𝓝 (tx 0 x)) := (continuous_const.tx continuous_id).tendsto x
  have hr : Tendsto (rad ∘ sp) (𝓝 (tx 0 x)) (𝓝 (rad x)) := by
    simpa using (continuous_rad.comp continuous_id.sp).tendsto (tx 0 x)
  rcases lt_or_ge (rad x) R with h | h
  · have e : scale R c =ᶠ[𝓝 (tx 0 x)] fun p => (c.Ω p)⁻¹ :=
      (hr.eventually (gt_mem_nhds h)).mono fun _ h => ite_eq_left h
    have i := l.inner hx h.le
    have v := l.vacuum hx
    have hn := v.self_of_nhds.cd_Ω.continuousAt.eventually_ne (i.self_of_nhds.1.trans_ne one_ne_zero)
    refine ⟨?_, ?_, fun h' => (h.not_ge h').elim, fun _ => ?_⟩
    · filter_upwards [i, ht.eventually e] with z hz he
      rw [he, hz.1, inv_one]
    · filter_upwards [v, hn, e.eventuallyEq_nhds] with p vp hne he
        using (vp.cd_Ω.inv hne).congr_of_eventuallyEq he
    · filter_upwards [e, hn] with p he hne
      rw [he, inv_mul_cancel₀ hne]
  · have edge1 (hle : rad x ≤ R) : ∀ᶠ p in 𝓝 (tx 0 x), c.Ω p = 1 := by
      have hp := l.radius_pos
      have hi := EdgeAPI.inner l.radius (l.static h) (by linarith)
      filter_upwards [ha h (by linarith), hi.1] with _ h h' using h.2.trans h'
    have e : scale R c =ᶠ[𝓝 (tx 0 x)] fun _ => 1 := by
      rcases lt_or_ge R (rad x) with h | h
      · exact (hr.eventually (le_mem_nhds h)).mono fun _ h => ite_eq_right (not_lt.mpr h)
      · exact (edge1 h).mono fun _ h => by simp [scale, h]
    refine ⟨ht.eventually e, e.eventuallyEq_nhds.mono fun _ he =>
      contDiffAt_const.congr_of_eventuallyEq he, fun _ => e, fun hr => ?_⟩
    filter_upwards [e, edge1 hr] with p he hp
    rw [he, hp, one_mul]

lemma normalize [EdgeAPI] (center : V 4) (low : 2 ≤ k) (hk : k ≤ ∞)
    (l : Leg k m R d c K) (ha : Aligned m R c)
    (hK : IsCompact K) (hs : ∀ x ∈ shelf R, tx 0 x ∈ K) (ht : 0 < T) :
    ∃ y φ, Paint k c K T center y φ ∧ Normalized m R (c.pull y φ) (y ⁻¹' K) ∧
      (∀ {S g}, (∀ x ∈ S, tx 0 x ∈ K) → Matches S g c → Matches S g (c.pull y φ)) := by
  obtain ⟨y, φ, r, e⟩ := Collar.extend (Y := id) (Φ := scale R c)
    center low hk hK (fun _ => l.vacuum) ht (compact_bottom hK) (fun _ => id)
    (fun _ hx => (scale_germs l ha hx).1.mono fun _ h => ⟨rfl, h⟩)
    (fun _ hx => (scale_germs l ha hx).2.1.mono fun _ h =>
      ⟨contDiffAt_id, by simp [jacmat_id], h⟩)
  refine ⟨y, φ, r, ⟨?_, ?_⟩, ?_⟩
  · intro x h h'
    have hx := hs x ⟨h, h'⟩
    filter_upwards [e x hx, ha h h', (scale_germs l ha hx).2.2.1 h] with p he hp hs
    rw [he.1, he.2]
    simpa only [Cap.pull, hs, one_pow, one_smul, pullback_id, id_eq, one_mul] using hp
  · intro x hx h
    rw [mem_preimage, (r.bottom x).1] at hx
    filter_upwards [e x hx, (scale_germs l ha hx).2.2.2 h] with p he hp using he.2.trans hp
  · intro S g s a x hx
    filter_upwards [e x (s x hx), a x hx] with p he hp
    rw [he.1, he.2]
    have u : scale R c p = 1 := by simp [scale, hp.2]
    simpa only [Cap.pull, u, one_pow, one_smul, pullback_id, id_eq, one_mul] using hp

lemma empty : Chamber k R d K ∅ 0 := ⟨isCompact_empty, by simp, by simp, by simp⟩

end Normalize

variable [Recolor] [EdgeAPI] [SecondAPI] [CurvatureAPI]

omit [Recolor] in
/-- Normalize while preserving a prescribed inner collar and radial property.
For this variant we use directly both paints, testing them at the pole. -/
public lemma Past.prepare_star [Cartan.RecolorAPI] (hk : 2 ≤ k) (hk' : k ≤ ∞) {v S g}
    (l : Past (k+10) m R d c K v) (s : AxisStar R c K v)
    (ch : Chamber (k+10) R d K S g) :
    ∃ c' K', Past k m R d c' K' v ∧ AxisStar R c' K' v ∧ Normalized m R c' K' ∧
      Matches S g c' := by
  have t := half_lt_self l.time_pos
  obtain ⟨_, _, r, h, a⟩ := Match.obtain_paint v hk hk' l.toLeg l.compact (fun _ => l.shelf_mem)
    ch (half_pos l.time_pos)
  have p := r.past hk t (l.of_le le_self_add)
  have b := r.star hk t (l.of_le le_self_add).toLeg s
  obtain ⟨_, _, r, n, f⟩ := Normalize.normalize v hk hk' p.toLeg h p.compact (fun _ => p.shelf_mem)
    (half_pos l.time_pos)
  exact ⟨_, _, r.past hk t p, r.star hk t p.toLeg b, n,
    f (fun _ hx => p.bottom.mpr (l.bottom.mp (ch.inner hx).1)) a⟩

public lemma Past.prepare (hk : 2 ≤ k) (hk' : k ≤ ∞) {v}
    (l : Past (k+10) m R d c K v) :
    ∃ c' K' v', Past k m R d c' K' v' ∧ Normalized m R c' K' := by
  obtain ⟨_, _, _, p, h, _⟩ := Recolor.past hk hk' l Normalize.empty
  obtain ⟨_, _, r, n, _⟩ := Normalize.normalize 0 hk hk' p.toLeg h p.compact (fun _ => p.shelf_mem)
    (half_pos p.time_pos)
  exact ⟨_, _, _, r.past hk (half_lt_self p.time_pos) p, n⟩

public lemma Future.prepare (hk : 2 ≤ k) (hk' : k ≤ ∞) {α a h}
    (l : Future (k+10) m R d α a c K h) :
    ∃ c' K' h', Future k m R d α a c' K' h' ∧ Normalized m R c' K' := by
  obtain ⟨_, _, _, p, ha, _⟩ := Recolor.future hk hk' l Normalize.empty
  obtain ⟨_, _, r, n, _⟩ := Normalize.normalize 0 hk hk' p.toLeg ha p.compact
    (fun _ => p.shelf_mem) one_pos
  exact ⟨_, _, _, r.future hk p, n⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
