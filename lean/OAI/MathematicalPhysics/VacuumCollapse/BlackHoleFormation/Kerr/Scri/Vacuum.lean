module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Regular
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Reflection
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Cross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shear-free conformal boundary
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Restriction of the Einstein-scale equation

For a first-power-jet regular metric, Ricci (and hence Schouten) is
little-o of inverse depth. Passing to the limit in the physical vacuum
equation implies nullness and shear-freeness at the face.
-/

section

open _root_.Filter
open scoped Topology _root_.ContDiff

open SmoothBranching.Coord

variable {k M : ℕ} {g f : V 4 → Mat 4 4} {z : V 4}

def RicciNear (g : V 4 → Mat 4 4) (z : V 4) : Prop :=
  ∀ᶠ w in 𝓝 z, 0 < x w → ricci (physical g) w = 0

lemma RicciNear.congr (h : RicciNear g z) (he : ∀ᶠ w in 𝓝 z, 0 < x w → f w = g w) :
    RicciNear f z := by
  filter_upwards [h, within_pos_congr he] with w hw he hp
  exact (ricci_congr (g := physical f) (g' := physical g) ((he hp).mono fun v hv => by
    rw [physical, hv]; rfl)).trans (hw hp)

local notation "ℒ" => 𝓝[Set.ofPred (fun w => 0 < x w)] z

private lemma det_inv_cont (hg : IsMetricAt 1 g z) :
    ContinuousAt (fun w => (g w)⁻¹) z :=
  (hg.contDiffAt.matrix_inv hg.det_ne).continuousAt

private lemma subcrit_ricci {p : ℝ} (hg : IsMetricAt 1 g z)
    (hm : Mild p x g z) (hd : ∀ᶠ w in ℒ, IsMetricAt 2 g w) :
    Tendsto (fun w => x w • ricci g w) ℒ (𝓝 0) := by
  have hD : Tendsto (fun w => x w • (jet2 g w).2) ℒ (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have he : Continuous (fun L : V 4 →L[ℝ] Mat 4 4 => L (Pi.single j 1)) :=
      continuous_id.clm_apply continuous_const
    refine ((he.tendsto 0).comp (hm.subcritical (Pi.single i 1))).congr'
      (hd.mono fun w hw => ?_)
    change x w • _ = x w • pd i (pd j g) w
    rw [SmoothBranching.pd_pd_eq hw.contDiffAt]
    rfl
  have h1 : Tendsto (fun w => ric2 (g w)⁻¹ (x w • (jet2 g w).2)) ℒ (𝓝 0) := by
    have hc : Continuous (fun q : Mat 4 4 × DDG 4 => ric2 q.1 q.2) :=
      (ric2.continuous.comp continuous_fst).clm_apply continuous_snd
    have h := (hc.tendsto ((g z)⁻¹, 0)).comp
      (((det_inv_cont hg).tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hD)
    simpa only [Function.comp_def, map_zero] using h
  let R w := ricContract (g w)⁻¹ (riemPair (christ g w) (fun i => pd i g w))
  have hc := (hg.christ_contDiffAt (s := 0) le_rfl).continuousAt
  have hp : ContinuousAt (fun w i => pd i g w) z :=
    continuousAt_pi.mpr fun i => (hg.contDiffAt.pd (m := 0) i le_rfl).continuousAt
  have hR : ContinuousAt R z :=
    (ricContract.continuous.continuousAt.comp (det_inv_cont hg)).clm_apply
      ((riemPair.continuous.continuousAt.comp hc).clm_apply hp)
  have h := h1.add (((continuous_x.tendsto z).smul hR.tendsto).mono_left nhdsWithin_le_nhds)
  rw [hm.zero, zero_smul, zero_add] at h
  refine h.congr' (hd.mono fun w hw => ?_)
  change ric2 (g w)⁻¹ _ + x w • R w = x w • ricci g w
  rw [map_smul, hw.ricci_eq_expr, ricciExpr_eq, smul_add, ← christ_eq_expr]
  rfl

private lemma elem (i j : Fin 4) : Continuous (fun m : Mat 4 4 => m i j) :=
  (contDiff_id (𝕜 := ℝ) (n := 0)).matrix_elem i j |>.continuous

private lemma subcrit_schouten {p : ℝ} (hg : IsMetricAt 1 g z)
    (hm : Mild p x g z) (hd : ∀ᶠ w in ℒ, IsMetricAt 2 g w) :
    Tendsto (fun w => x w • schouten g w) ℒ (𝓝 0) := by
  have hr := subcrit_ricci hg hm hd
  have hs : Tendsto (fun w => x w * scalar g w) ℒ (𝓝 0) := by
    have h (i j : Fin 4) :
        Tendsto (fun w => x w * ((g w)⁻¹ i j * ricci g w i j)) ℒ (𝓝 0) := by
      have ht : Tendsto (fun w => x w * ricci g w i j) ℒ (𝓝 0) :=
        ((elem i j).tendsto 0).comp hr
      have hu := (((elem i j).tendsto _).comp
        ((det_inv_cont hg).tendsto.mono_left nhdsWithin_le_nhds)).mul ht
      rw [mul_zero] at hu
      exact hu.congr fun _ => mul_left_comm ..
    simpa only [scalar, Finset.mul_sum, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => h i j)
  have h := (hr.sub ((hs.div_const 6).smul
    (hg.contDiffAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).const_smul (1/2 : ℝ)
  rw [zero_div, zero_smul, sub_zero, smul_zero] at h
  exact h.congr fun w => by
    rw [schouten, smul_comm (x w), smul_sub (x w), smul_smul (x w), ← mul_div_assoc]

private lemma scale_eq (hg : IsMetricAt 2 g z) (hz : x z ∈ Ioo 0 2)
    (hr : ricci (physical g) z = 0) :
    scaleSlot g x 0 z • g z = hessian g x z + x z • schouten g z := by
  let := makeCurvatureAPI
  have hx : ContDiffAt ℝ 2 x z := contDiffAt_x hz.2
  have hp : IsMetricAt 2 (physical g) z :=
    ⟨((hx.pow 2).inv (pow_ne_zero _ hz.1.ne')).smul hg.contDiffAt,
      hg.eventually_isSymm.mono fun _ hw => hw.smul _,
      (hg.smul (inv_ne_zero (pow_ne_zero 2 hz.1.ne'))).det_ne⟩
  have he : ∀ᶠ w in 𝓝 z, g w = (x w)^2 • physical g w :=
    (continuous_x.continuousAt.eventually (lt_mem_nhds hz.1)).mono fun _ hw =>
      (smul_inv_smul₀ (pow_ne_zero 2 hw.ne') _).symm
  rw [(hg.conformal_ricci_iff hp hx hz.1.ne' he 0).mp (hr.trans (zero_smul ..).symm),
    sub_add_cancel]

private lemma slot_limit {H : Mat 4 4} {s : V 4 → ℝ} (hz : x z = 0)
    (hg : IsMetricAt 1 g z) (h : Tendsto (fun w => s w • g w) ℒ (𝓝 H)) :
    ∃ c : ℝ, Tendsto s ℒ (𝓝 c) ∧ H = c • g z := by
  have : (ℒ).NeBot := neBot_inside hz.ge
  have hn : ∃ i j, g z i j ≠ 0 := by
    by_contra! he
    exact hg.det_ne ((congrArg Matrix.det (show g z = 0 from Matrix.ext he)).trans Matrix.det_zero)
  obtain ⟨i, j, hij⟩ := hn
  have ht : Tendsto g ℒ (𝓝 (g z)) := hg.contDiffAt.continuousAt.continuousWithinAt
  have h1 : Tendsto (fun w => s w * g w i j) ℒ (𝓝 (H i j)) :=
    ((elem i j).tendsto _).comp h
  have h2 : Tendsto (fun w => g w i j) ℒ (𝓝 (g z i j)) :=
    ((elem i j).tendsto _).comp ht
  have hs : Tendsto s ℒ (𝓝 (H i j / g z i j)) :=
    (h1.div h2 hij).congr' ((h2.eventually (eventually_ne_nhds hij)).mono fun _ hw =>
      mul_div_cancel_right₀ _ hw)
  exact ⟨_, hs, tendsto_nhds_unique h (hs.smul ht)⟩

/-- Null and shear free in the gauge with defining function `x`. -/
structure Pure (g : V 4 → Mat 4 4) (z : V 4) : Prop where
  null : fderiv ℝ x z (normal g z) = 0
  shear : ∃ c : ℝ, hessian g x z = c • g z

lemma pure_of_vacuum (hc : Co k M g z) (hk : 1 ≤ k) (hM : 0 < M) (hz : x z = 0)
    (hs : ∀ᶠ w in 𝓝 z, (g w).IsSymm) (hn : (g z).det ≠ 0) (hr : RicciNear g z) :
    Pure g z := by
  have : (ℒ).NeBot := neBot_inside hz.ge
  have hg : IsMetricAt 1 g z := ⟨hc.base, hs, hn⟩
  have hx : ContDiffAt ℝ 2 x z := contDiffAt_x (hz.trans_lt zero_lt_two)
  have hm := hc.mild hk hM hz
  have hd : ∀ᶠ w in ℒ, IsMetricAt 2 g w := by
    obtain ⟨_, _, he⟩ := hm.chain
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [hg.eventually (by simp), he] with w hg h hw
    exact ⟨(h hw).1, hg.eventually_isSymm, hg.det_ne⟩
  have ht : Tendsto (fun w => scaleSlot g x 0 w • g w) ℒ (𝓝 (hessian g x z)) := by
    have hess := (hg.hessian_contDiffAt (r := 0) hx).continuousAt
    have ht := (hess.tendsto.mono_left nhdsWithin_le_nhds).add (subcrit_schouten hg hm hd)
    rw [add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hd, self_mem_nhdsWithin, eventually_nhdsWithin_iff.mpr hr,
      (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (hz.trans_lt zero_lt_two))] with w hd hw hr hw'
    exact (scale_eq hd ⟨hw, hw'⟩ hr).symm
  obtain ⟨c, ht, hc⟩ := slot_limit hz hg ht
  refine ⟨?_, _, hc⟩
  have hn' : ContinuousAt (normal g) z :=
    (contDiffAt_normalMap (j := 0) (hz.trans_lt zero_lt_two) hn).continuousAt.comp
      (f := fun w => (w, g w)) (continuousAt_id.prodMk hg.contDiffAt.continuousAt)
  have hl := ((hx.continuousAt_fderiv (by decide)).clm_apply hn').tendsto
  have hv := ((tendsto_const_nhds (x := (2:ℝ))).mul
    (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).mul ht
  rw [hz, mul_zero, zero_mul] at hv
  refine tendsto_nhds_unique_of_eventuallyEq (hl.mono_left nhdsWithin_le_nhds) hv ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  change 0 < x w at hw
  rw [scaleSlot_eq g hw.ne', zero_div, zero_add, ← covX_dot]
  rfl

lemma symmetric_reflection (hz : x z = 0)
    (hc : ContDiffAt ℝ 1 (extend g) z)
    (h : ∀ᶠ w in 𝓝 z, 0 < x w → (g w).IsSymm) :
    ∀ᶠ w in 𝓝 z, (extend g w).IsSymm := by
  filter_upwards [hc.eventually (by simp), h.eventually_nhds,
    eventually_mirror (a := -1) (by norm_num) hz h,
    eventually_mirror (a := -2) (by norm_num) hz h] with w hc hw h1 h2
  rcases lt_or_ge (x w) 0 with he | he
  · rw [extend_neg _ he]
    exact ((h1 he).smul _).sub ((h2 he).smul _)
  · have := neBot_inside he
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc.matrix_transpose).continuousAt.tendsto.mono_left
        (show 𝓝[{p | 0 < x p}] w ≤ _ from nhdsWithin_le_nhds))
      (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr (hw.mono fun v hv hv' => ?_))
    change (extend g v).IsSymm
    rw [extend_pos _ hv']
    exact hv hv'

end

/-!
## Metric transport from the pure-trace equation

The face metric pulled back by any C² family which follows boundary
generators changes by a scalar multiplier.

Pull back the identity x = 0 along that family. Differentiating once
gives orthogonality (`perp`); twice gives `accel`, the component (paired
with the generator velocity) of the covariant second derivative. By
differentiating orthogonality and using metric compatibility `compat`,
we thus have an expression also for metric derivatives along the generator
(`induced_transport`).
-/

section

open _root_.Filter SmoothBranching.Coord
open scoped Topology

variable {g : V 4 → Mat 4 4} {z : V 4}

/-- The Hessian coefficient. -/
def rho (g : V 4 → Mat 4 4) (z : V 4) := ((g z)⁻¹ * hessian g x z) 0 0

lemma Pure.hessian_eq (h : Pure g z) (hd : (g z).det ≠ 0) :
    hessian g x z = rho g z • g z := by
  obtain ⟨c, hc⟩ := h.shear
  rw [rho, hc, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

def halfRate (g : V 4 → Mat 4 4) (z : V 4) := (normal g z 0)⁻¹ * rho g z

lemma continuousAt_halfRate (hg : IsMetricAt 1 g z) (hx : x z < 2) (hf : normal g z 0 ≠ 0) :
    ContinuousAt (halfRate g) z := by
  have hc := hg.contDiffAt.of_le (show 0 ≤ _ from by decide)
  have hn : ContDiffAt ℝ 0 (normal g) z :=
    (contDiffAt_normalMap hx hg.det_ne).comp z (f := fun w => (w, g w))
      (contDiffAt_id.prodMk hc)
  have hr : ContDiffAt ℝ 0 (rho g) z :=
    ((hc.matrix_inv hg.det_ne).matrix_mul
      (hg.hessian_contDiffAt (r := 0) (contDiffAt_x hx))).matrix_elem 0 0
  exact (((continuous_apply 0).continuousAt.comp hn.continuousAt).inv₀ hf).mul hr.continuousAt

lemma bil_gen (hd : (g z).det ≠ 0) (w : V 4) :
    bil (g z) w (gen g z) = (normal g z 0)⁻¹ * fderiv ℝ x z w := by
  rw [gen, bil_smul_right, normal, bil, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec,
    ← covX_dot, dotProduct_comm w]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → V 4} {p a : E}

/-- Ambient pullback metric as scalar coefficient on two constant vectors. -/
def induced (g : V 4 → Mat 4 4) (f : E → V 4) (v w : E) (p : E) :=
  bil (g (f p)) (fderiv ℝ f p v) (fderiv ℝ f p w)

lemma induced_symm (h : (g (f p)).IsSymm) (v w : E) :
    induced g f v w p = induced g f w v p := bil_comm h _ _

private def bend (g : V 4 → Mat 4 4) (f : E → V 4) (p a v : E) :=
  fderiv ℝ (fderiv ℝ f) p a v +
    christApply g (f p) (fderiv ℝ f p a) (fderiv ℝ f p v)

/-- A family on the face following the generator in fixed direction a. -/
structure Follows (g : V 4 → Mat 4 4) (f : E → V 4) (a p : E) : Prop where
  metric : IsMetricAt 1 g (f p)
  pure : Pure g (f p)
  cd : ContDiffAt ℝ 2 f p
  face : x ∘ f =ᶠ[𝓝 p] fun _ => 0
  velocity : fderiv ℝ f p a = gen g (f p)

namespace Follows

variable (h : Follows g f a p)
include h

private lemma symm (v w : E) : bend g f p v w = bend g f p w v := by
  let := makeCurvatureAPI
  exact congrArg₂ (· + ·) (h.cd.isSymmSndFDerivAt (by simp) v w)
    (h.metric.christApply_symm ..)

private lemma df : DifferentiableAt ℝ f p := h.cd.differentiableAt (by decide)
private lemma ddf : DifferentiableAt ℝ (fderiv ℝ f) p :=
  (h.cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
private lemma dg : DifferentiableAt ℝ g (f p) := h.metric.contDiffAt.differentiableAt one_ne_zero
private lemma cx : ContDiffAt ℝ 2 x (f p) :=
  contDiffAt_x (h.face.self_of_nhds.trans_lt zero_lt_two)

lemma perp (v : E) : induced g f v a p = 0 := by
  rw [induced, h.velocity, bil_gen h.metric.det_ne,
    ← ContinuousLinearMap.comp_apply, ← fderiv_comp p (h.cx.differentiableAt (by decide)) h.df,
    h.face.fderiv_eq, fderiv_const_apply, zero_apply, mul_zero]

lemma differentiable (v w : E) : DifferentiableAt ℝ (induced g f v w) p :=
  (h.dg.comp p h.df).bil (h.ddf.clm_apply (differentiableAt_const v))
    (h.ddf.clm_apply (differentiableAt_const w))

private lemma accel (v w : E) :
    bil (g (f p)) (bend g f p v w) (fderiv ℝ f p a) =
      -(halfRate g (f p) * induced g f v w p) := by
  have he := fderiv_fderiv_comp h.cx h.cd v w
  rw [h.face.fderiv.fderiv_eq] at he
  simp at he
  have hh := bil_hessian (g := g) h.cx (fderiv ℝ f p v) (fderiv ℝ f p w)
  rw [h.pure.hessian_eq h.metric.det_ne, smul_bil] at hh
  rw [h.velocity, bil_gen h.metric.det_ne, bend, map_add, halfRate, induced,
    mul_assoc, hh, ← mul_neg]
  congr 1
  rw [neg_sub, sub_eq_add_neg, add_comm, ← eq_neg_of_add_eq_zero_left he.symm]

private lemma compat (u v w : E) :
    fderiv ℝ (induced g f v w) p u =
      bil (g (f p)) (bend g f p u v) (fderiv ℝ f p w) +
      bil (g (f p)) (fderiv ℝ f p v) (bend g f p u w) := by
  let := makeCurvatureAPI
  have hd (v : E) :
      fderiv ℝ (fun q => fderiv ℝ f q v) p u = fderiv ℝ (fderiv ℝ f) p u v := by
    rw [fderiv_clm_apply h.ddf (differentiableAt_const v), fderiv_const_apply]
    simp
  refine (fderiv_bil (h.dg.comp p h.df)
    (h.ddf.clm_apply (differentiableAt_const v))
    (h.ddf.clm_apply (differentiableAt_const w)) u).trans ?_
  rw [hd, hd, fderiv_comp p h.dg h.df, ContinuousLinearMap.comp_apply,
    h.metric.bil_fderiv, bend, bend, bil_add_left, bil_add_right, Function.comp_apply]
  abel

end Follows

lemma induced_transport (he : ∀ᶠ q in 𝓝 p, Follows g f a q) (v w : E) :
    fderiv ℝ (induced g f v w) p a =
      2 * halfRate g (f p) * induced g f v w p := by
  have h := he.self_of_nhds
  have hb (v w : E) :
      bil (g (f p)) (fderiv ℝ f p v) (bend g f p a w) =
        halfRate g (f p) * induced g f w v p := by
    have he : induced g f v a =ᶠ[𝓝 p] fun _ => 0 := he.mono fun _ h => h.perp v
    have hc := h.compat w v a
    rw [he.fderiv_eq, fderiv_const_apply, zero_apply, h.accel, h.symm w a] at hc
    exact neg_add_eq_zero.mp hc.symm |>.symm
  rw [h.compat, bil_comm h.metric.isSymm, hb, hb, induced_symm h.metric.isSymm w v,
    two_mul, add_mul]

private lemma evolve {q r : ℝ → ℝ} (hr : Continuous r)
    (hq : ∀ t, HasDerivAt q (r t * q t) t) (s t : ℝ) :
    Real.exp (-(∫ u in s..t, r u)) * q t = q s := by
  let e (t : ℝ) := Real.exp (-(∫ u in s..t, r u))
  have hd (t : ℝ) : HasDerivAt (fun t => e t * q t) 0 t := by
    have he : HasDerivAt e (e t * -r t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable s t)
        hr.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuousAt).neg.exp
    have h := he.mul (hq t)
    rw [mul_assoc, neg_mul, mul_neg, neg_add_cancel] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s
  simpa only [e, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] using h

lemma transport_limit {I : Type} {q : ℝ → I → ℝ} {r : ℝ → ℝ} {b : I → ℝ}
    {l : Filter ℝ} [l.NeBot] (hr : Continuous r)
    (hq : ∀ t i, HasDerivAt (fun t => q t i) (r t * q t i) t)
    (hl : ∀ i, Tendsto (fun t => q t i) l (𝓝 (b i))) (hb : ∃ i, 0 < b i) (t : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, q t i = a * b i := by
  obtain ⟨j, hj⟩ := hb
  let f s := Real.exp (-(∫ u in t..s, r u))
  have hf (s i) : f s * q s i = q t i :=
    evolve hr (fun t => hq t i) t s
  obtain ⟨s, hs⟩ := ((hl j).eventually (lt_mem_nhds hj)).exists
  have ht : 0 < q t j := (hf s j).symm ▸ mul_pos (Real.exp_pos _) hs
  refine ⟨_, div_pos ht hj, fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hj.ne']
  exact tendsto_nhds_unique_of_eventuallyEq ((hl j).const_mul _) ((hl i).const_mul _)
    (.of_forall fun s => by beta_reduce; rw [← hf s i, ← hf s j, mul_right_comm])

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
