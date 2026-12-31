module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import Mathlib.Tactic.ScopedNS

/-!
# The Yang–Mills current in the Cartan system

For the incoming news construction, as an alternative regular system
to that in CLK.

This file treats the basic calculus and covariance of the operator.
It proves the Dirac identities for normality, uses them to show the
current vanishes in exact vacuum, and proves covariant conservation
of the current. Then it proves propagation of the constraints for the
reduced system on cone regions (using `NP.EnergyAPI`).

This proves `Cartan.YMAPI` and `NP.G.SubsidiaryAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open scoped SmoothAt TangentTactic TensorLinear

section
namespace Cartan.YM

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {A : Conn} {x : V 4} {r : ℕ∞ω}

/-! ## Basic calculus -/

variable {s : V 4 → Mat 6 6}

public section

lemma cd_gInv (ha : Regular A r x) : ContDiffAt ℝ r (gInv A) x :=
  (cd_metric ha.cd).matrix_inv ha.good.det

lemma cd_Gamma (ha : Regular A (r+1) x) : ContDiffAt ℝ r (Gamma A) x :=
  ha.isMetricAt.christ_contDiffAt le_rfl

lemma cd_nablaF (ha : Regular A (r+1+1) x) : ContDiffAt ℝ r (nablaF A) x := by
  have h : Regular A (r+1) x := ha.of_le le_self_add
  unfold nablaF
  have := cd_F ha.cd
  have := h.cd
  have := cd_Gamma h
  smooth_at; exact le_self_add

lemma cd_ym (ha : Regular A (r+1+1) x) : ContDiffAt ℝ r (ym A) x := by
  unfold ym
  have h : Regular A r x := ha.of_le (le_trans le_self_add le_self_add)
  have := cd_gInv h
  have := cd_nablaF ha
  smooth_at

lemma cd_adD (ha : Regular A r x) (hs : ContDiffAt ℝ (r+1) s x) :
    ContDiffAt ℝ r (adD A s) x := by
  unfold adD
  have := ha.cd
  smooth_at; exact le_self_add

lemma diff_F (ha : Regular A 2 x) : DifferentiableAt ℝ (F A) x :=
  (cd_F (k := 1) ha.cd).differentiableAt one_ne_zero

lemma adD_skew (ha : Regular A r x) (hs : DifferentiableAt ℝ s x)
    (sk : ∀ᶠ y in 𝓝 x, skew (s y)) (i : Fin 4) :
    skew (adD A s x i) := by
  rw [adD, add_sub_assoc]
  exact (skew_pd hs sk).add ((ha.good.sk i).comm sk.self_of_nhds)

lemma pd_F_antisymm (ha : Regular A 2 x) (i j k : Fin 4) :
    pd i (F A) x j k = -pd i (F A) x k j := by
  have h : (fun y => F A y j k) = fun y => -F A y k j := funext fun _ => F_antisymm ..
  have h' := congrArg (fun f => pd i f x) h
  tangent_deriv at h'
  · exact h'
  exact diff_F ha

lemma nablaF_antisymm (ha : Regular A 2 x) (i j k : Fin 4) :
    nablaF A x i j k = -nablaF A x i k j := by
  tensor_linear unfolding [nablaF] [pd_F_antisymm ha, F_antisymm A x]

lemma nablaF_skew (ha : Regular A 2 x) (i j k : Fin 4) :
    skew (nablaF A x i j k) := by
  have hf := (ha.of_le (k' := 1) (by decide)).skew_F
  unfold nablaF
  rw [add_sub_assoc]
  refine ((skew.add ?_ ((ha.good.sk i).comm (hf j k))).sub
    (skew_sum fun _ _ => (hf _ _).smul _)).sub (skew_sum fun _ _ => (hf _ _).smul _)
  have df := diff_F ha
  rw [← pd_apply df, ← pd_apply (differentiableAt_pi.mp df j)]
  apply skew_pd (differentiableAt_pi.mp (differentiableAt_pi.mp df j) k)
  exact ((ha.of_le (k' := 1) (by decide)).eventually (by decide)).mono fun y hy => hy.skew_F j k

lemma ym_skew (ha : Regular A 2 x) (i : Fin 4) : skew (ym A x i) :=
  skew_sum fun _ _ => skew_sum fun _ _ => (nablaF_skew ha ..).smul _

lemma reduced_skew (ha : Regular A 2 x) (hs : DifferentiableAt ℝ s x)
    (sk : ∀ᶠ y in 𝓝 x, skew (s y)) (i : Fin 4) :
    skew (reduced A s x i) :=
  (ym_skew ha i).add (adD_skew ha hs sk i)

lemma reduced_congr {B : Conn} {t : V 4 → Mat 6 6}
    (hab : A =ᶠ[𝓝 x] B) (hst : s =ᶠ[𝓝 x] t) :
    reduced A s x = reduced B t x := by
  have hg : Gamma A x = Gamma B x :=
    Coord.christ_congr (hab.mono fun _ h => congrArg metric h)
  have hf : F A =ᶠ[𝓝 x] F B :=
    hab.eventuallyEq_nhds.mono fun _ => F_congr
  funext i
  simp only [reduced, adD, ym, gInv, nablaF, hab.eq_of_nhds, hg,
    hf.pd_eq, hf.eq_of_nhds, hst.pd_eq, hst.eq_of_nhds]

lemma Gamma_symm [CurvatureAPI] (ha : Regular A 1 x) (l i j : Fin 4) :
    Gamma A x l i j = Gamma A x l j i :=
  ha.isMetricAt.christ_symm l i j

lemma bianchi [CurvatureAPI] (ha : Regular A 2 x) (i j k : Fin 4) :
    nablaF A x i j k + nablaF A x j k i + nablaF A x k i j = 0 := by
  -- The Christoffel terms drop out by symmetry.
  let d (a b c : Fin 4) :=
    pd a (F A) x b c + A x a * F A x b c - F A x b c * A x a
  have hd : d i j k + d j k i + d k i j = 0 := by
    have := ha.cd
    unfold d F
    tangent_deriv (disch := intros; apply ContDiffAt.differentiableAt_one; smooth_at; try decide)
    tensor_linear [pd_comm ha.cd]
  have he (a b c : Fin 4) :
      nablaF A x a b c =
        d a b c - (∑ l, Gamma A x l a b • F A x l c) -
          ∑ l, Gamma A x l a c • F A x b l := rfl
  rw [he, he, he]
  tensor_linear [hd, Gamma_symm (ha.of_le (by decide)), F_antisymm A x]

end

/-! ## Coordinate and constant gauge covariance -/

section

variable {f : V 4 → V 4}

/-- Components in the *tractor* indices; these transform as two-forms. -/
def component (A : Conn) (a b : Fin 6) (x : V 4) : Mat 4 4 :=
  Matrix.of fun i j => F A x i j a b

lemma pd_component (ha : Regular A 2 x) (a b : Fin 6) (l i j : Fin 4) :
    pd l (component A a b) x i j = pd l (F A) x i j a b := by
  unfold component
  tangent_deriv
  · rfl
  exact diff_F ha

lemma cd_component (ha : Regular A 2 x) (a b : Fin 6) :
    ContDiffAt ℝ 1 (component A a b) x := by
  have := cd_F (k := 1) ha.cd
  unfold component
  smooth_at

def gaugeTerm (A : Conn) (x : V 4) (k : Fin 4) : Mat 6 6 :=
  ∑ i, ∑ j, gInv A x i j • (A x i * F A x j k - F A x j k * A x i)

lemma ym_component (ha : Regular A 2 x) (a b : Fin 6) (k : Fin 4) :
    ym A x k a b =
      Coord.div (toMetric A) (component A a b) x k + gaugeTerm A x k a b := by
  simp only [Coord.div, Coord.nabla, pd_component ha]
  unfold toMetric
  tensor_linear unfolding [ym, nablaF, gInv, Gamma, gaugeTerm, component]

lemma component_pullback [GaugeAPI] (hf : ContDiffAt ℝ 2 f x)
    (ha : Regular A 2 (f x)) (a b : Fin 6) :
    component (pullback A f) a b x = Coord.pullback f (component A a b) x := by
  have h := F_pullback (ha.cd.differentiableAt (by decide)) hf
  tensor_linear unfolding [component, Coord.pullback, pull] [h]

lemma div_component_pullback [GaugeAPI] [CurvatureAPI]
    (hf : ContDiffAt ℝ 2 f x) (hd : (jacmat f x).det ≠ 0)
    (ha : Regular A 2 (f x)) (a b : Fin 6) :
    Coord.div (toMetric (pullback A f)) (component (pullback A f) a b) x =
      (jacmat f x)ᵀ *ᵥ Coord.div (toMetric A) (component A a b) (f x) := by
  have h : component (pullback A f) a b =ᶠ[𝓝 x] Coord.pullback f (component A a b) := by
    filter_upwards [hf.eventually (by decide),
      hf.continuousAt.eventually (ha.eventually (by decide))]
      with y hfy hay using component_pullback hfy hay a b
  have m : Coord.IsMetricAt 1 (toMetric A) (f x) := ha.isMetricAt.of_le (by decide)
  rw [← m.div_pullback hf hd (cd_component ha a b)]
  exact Coord.div_congr (Eventually.of_forall (metric_pullback A f)) h

lemma gaugeTerm_pullback [GaugeAPI]
    (hf : ContDiffAt ℝ 2 f x) (hd : (jacmat f x).det ≠ 0)
    (ha : Regular A 2 (f x)) :
    gaugeTerm (pullback A f) x = pullback (gaugeTerm A) f x := by
  have h : jacmat f x * gInv (pullback A f) x * (jacmat f x)ᵀ = gInv A (f x) := by
    rw [gInv, metric_pullback, push_inv_pull _ hd, gInv]
  have e := F_pullback (ha.cd.differentiableAt (by decide)) hf
  tensor_linear unfolding [gaugeTerm, pullback] [h, e]

lemma ym_pullback [GaugeAPI] [CurvatureAPI]
    (hf : ContDiffAt ℝ 3 f x) (hd : (jacmat f x).det ≠ 0)
    (ha : Regular A 2 (f x)) :
    ym (pullback A f) x = pullback (ym A) f x := by
  have hf2 := hf.of_le (show 2 ≤ (3 : ℕ∞ω) from by decide)
  funext i a b
  rw [ym_component (ha.pullback hf hd),
    div_component_pullback hf2 hd ha, gaugeTerm_pullback hf2 hd ha]
  tensor_linear unfolding [pullback] [ym_component ha]

lemma adD_pullback (hf : DifferentiableAt ℝ f x) (hs : DifferentiableAt ℝ s (f x)) :
    adD (pullback A f) (s ∘ f) x = pullback (adD A s) f x := by
  funext i
  rw [adD, pd_comp hs hf, fderiv_apply_eq_sum_pd, Function.comp_apply]
  tensor_linear unfolding [adD, pullback, jacmat]

lemma reduced_pullback [GaugeAPI] [CurvatureAPI]
    (hf : ContDiffAt ℝ 3 f x) (hd : (jacmat f x).det ≠ 0)
    (ha : Regular A 2 (f x)) (hs : DifferentiableAt ℝ s (f x)) :
    reduced (pullback A f) (s ∘ f) x = pullback (reduced A s) f x := by
  funext i
  rw [reduced, ym_pullback hf hd ha, adD_pullback (hf.differentiableAt (by decide)) hs]
  unfold pullback reduced
  simp only [smul_add, Finset.sum_add_distrib]

end

section

/-- Constant boost. Under conjugation by the boost, the metric scales
by a constant and so the Yang–Mills current picks up the inverse factor. -/
def boost (h : Mat 6 6) (A : Conn) : Conn :=
  fun y j => h * A y j * h⁻¹

variable {h : Mat 6 6}

lemma metric_boost (ha : Regular A r x) (hh : IsGauge h) :
    (fun z => metric (boost h A z)) =ᶠ[𝓝 x] factor h ^ 2 • toMetric A := by
  filter_upwards [ha.eventually_good] with z hz
  rw [show boost h A = changeGauge A (fun _ => h) from (changeGauge_const ..).symm]
  exact metric_changeGauge hz.sk (differentiableAt_const h) (.of_forall fun _ => hh)

lemma Gamma_boost (ha : Regular A r x) (hh : IsGauge h) :
    Gamma (boost h A) x = Gamma A x := by
  change Coord.christ _ x = _
  rw [Coord.christ_congr (metric_boost ha hh),
    Coord.christ_smul (pow_ne_zero 2 hh.factor_ne)]
  rfl

lemma nablaF_boost [GaugeAPI] (ha : Regular A 2 x) (hh : IsGauge h) (i j k : Fin 4) :
    nablaF (boost h A) x i j k = h * nablaF A x i j k * h⁻¹ := by
  have e : F (boost h A) =ᶠ[𝓝 x] fun y a b => h * F A y a b * h⁻¹ := by
    filter_upwards [ha.eventually (by decide)] with y hy
    funext a b
    rw [show boost h A = changeGauge A (fun _ => h) from (changeGauge_const ..).symm]
    exact F_changeGauge (hy.cd.differentiableAt (by decide)) contDiffAt_const hh.det_ne ..
  simp only [nablaF, Gamma_boost ha hh, e.eq_of_nhds, e.pd_eq]
  tangent_deriv
  · tensor_linear unfolding [boost] [mat_inv_mul hh.det_ne]
  exact diff_F ha

lemma ym_boost [GaugeAPI] (ha : Regular A 2 x) (hh : IsGauge h) (i : Fin 4) :
    ym (boost h A) x i = (factor h ^ 2)⁻¹ • (h * ym A x i * h⁻¹) := by
  simp only [ym, nablaF_boost ha hh, gInv, (metric_boost ha hh).eq_of_nhds,
    Pi.smul_apply, mat_inv_real_smul, toMetric]
  tensor_linear

lemma adD_boost (hs : DifferentiableAt ℝ s x) (hh : IsGauge h) (c : ℝ) (i : Fin 4) :
    adD (boost h A) (fun y => c • (h * s y * h⁻¹)) x i =
      c • (h * adD A s x i * h⁻¹) := by
  unfold adD
  tangent_deriv
  · tensor_linear unfolding [boost] [mat_inv_mul hh.det_ne]
  exact hs

lemma reduced_boost [GaugeAPI] {d : ℝ} (ha : Regular A 2 x)
    (hs : DifferentiableAt ℝ s x)
    (hi : hᵀ * tau * h = tau) (hx : h *ᵥ X = d • X) (i : Fin 4) :
    reduced (boost h A) (fun y => d ^ 2 • (h * s y * h⁻¹)) x i =
      d ^ 2 • (h * reduced A s x i * h⁻¹) := by
  have hh : IsGauge h := ⟨hi, d, hx⟩
  rw [reduced, reduced, ym_boost ha hh, adD_boost hs hh, factor_eq hx, inv_pow, inv_inv,
    Matrix.mul_add, Matrix.add_mul, smul_add]

end

/-! ## Subsidiary identities

We use first-order identities instead of differentiating up to subsidiary
wave equations. `K = F X` obeys the two Maxwell equations sourced by
the other contractions `L` and `dK` (and by the current unless Yang–Mills
holds). Meanwhile the pair `(L, dK)` satisfies a Dirac equation (d and
div equations on the odd forms), sourced by `K` and the current.
All sources are of order zero.

These identities serve a double purpose. In exact vacuum, the normality
conditions imply that the current vanishes on the physical interior.
Conversely, the Minkowski-cone construction will use them dynamically:
after restoring the Yang–Mills equation, they give a closed system for
propagating normality.

We also treat the Maxwell equations for `F I` with a variable tractor `I`.
-/

public lemma gInv_symm (A : Conn) (x : V 4) :
    (gInv A x)ᵀ = gInv A x :=
  (isSymm_metric _).inv

/-! ### Maxwell equations -/

section

variable {I : V 4 → V 6}

/-- Curvature applied to a tractor; gives `K` at `X`. -/
def slot (A : Conn) (I : V 4 → V 6) (x : V 4) (a b : Fin 4) : V 6 :=
  F A x a b *ᵥ I x

lemma slot_skew (A : Conn) (I : V 4 → V 6) (x : V 4) (a b : Fin 4) :
    slot A I x a b = -slot A I x b a := by
  rw [slot, slot, F_antisymm A x a b, Matrix.neg_mulVec]

lemma diff_slot (ha : Regular A 2 x) (hI : DifferentiableAt ℝ I x) :
    DifferentiableAt ℝ (slot A I) x :=
  differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b =>
    (differentiableAt_pi.mp (differentiableAt_pi.mp (diff_F ha) a) b).matrix_mulVec hI

/-- Covariant derivative of `F I`, via Leibniz rule. -/
def slotD (A : Conn) (I : V 4 → V 6) (x : V 4) (a b c : Fin 4) : V 6 :=
  nablaF A x a b c *ᵥ I x + F A x b c *ᵥ D A I x a

lemma pd_slot (ha : Regular A 2 x) (hI : DifferentiableAt ℝ I x) (a b c : Fin 4) :
    pd a (slot A I) x b c =
      slotD A I x a b c - A x a *ᵥ slot A I x b c +
      (∑ j, Gamma A x j a b • slot A I x j c) +
      (∑ j, Gamma A x j a c • slot A I x b j) := by
  unfold slot
  tangent_deriv (disch := first | exact diff_F ha | exact hI)
  tensor_linear unfolding [slotD, nablaF, D]

lemma curl_slot [CurvatureAPI] (ha : Regular A 2 x) (a b c : Fin 4) :
    slotD A I x a b c + slotD A I x b c a + slotD A I x c a b =
      F A x b c *ᵥ D A I x a + F A x c a *ᵥ D A I x b + F A x a b *ᵥ D A I x c := by
  tensor_linear unfolding [slotD] [bianchi ha a b c]

lemma div_slot (b : Fin 4) :
    ∑ i, ∑ j, gInv A x i j • slotD A I x i j b =
      ym A x b *ᵥ I x + ∑ i, ∑ j, gInv A x i j • (F A x j b *ᵥ D A I x i) := by
  tensor_linear unfolding [slotD, ym]

lemma slotD_eq_zero (ha : Regular A 2 x) (hI : DifferentiableAt ℝ I x)
    (h : slot A I =ᶠ[𝓝 x] fun _ => 0) : slotD A I x = 0 := by
  funext a b c
  have h' := pd_slot ha hI a b c
  simpa [pd_const, h.pd_eq, h.eq_of_nhds] using h'.symm

/-- Covariant derivative of `K`. -/
def nabK (A : Conn) := slotD A (fun _ => X)

lemma curl_K [CurvatureAPI] (ha : Regular A 2 x) (a b c : Fin 4) :
    nabK A x a b c + nabK A x b c a + nabK A x c a b = dK A x a b c := by
  unfold nabK dK
  rw [curl_slot ha, D_X]

lemma div_K (b : Fin 4) :
    ∑ i, ∑ j, gInv A x i j • nabK A x i j b =
      ym A x b *ᵥ X + L A x b := by
  simp only [nabK, div_slot, D_X]
  tensor_linear unfolding [gInv, L] [gInv_symm A x]

end

/-! ### Dirac equation

To separate the terms manifestly of order `K`, we use *corrected*
derivatives. In both `L` and `dK`, the product being differentiated is
`F e`. In computing derivatives using the Leibniz rule, pretend that

`F ∇e = -g F Y`.

This is the idealized case `K = 0`. We first do the algebra with the
corrected derivatives (the Dirac equation is then exact up to sources
from the Yang–Mills current), then compute how they differ from actual
derivatives.
-/

variable (A x)

/-- `(∇a F_bc) e_d`. -/
def jet (a b c d : Fin 4) : V 6 :=
  nablaF A x a b c *ᵥ e (A x) d

/-- `F Y`. -/
def fy (b c : Fin 4) : V 6 :=
  F A x b c *ᵥ Y (A x)

/-- Idealized covariant derivative `∇a (F_bc e_d)`. -/
def ideal (a b c d : Fin 4) : V 6 :=
  jet A x a b c d - metric (A x) a d • fy A x b c

/-- Idealized covariant derivative of `L`. -/
def idealL (a c : Fin 4) : V 6 :=
  ∑ i, ∑ j, gInv A x i j • ideal A x a i c j

/-- Idealized covariant derivative of `dK`. -/
def idealM (a b c d : Fin 4) : V 6 :=
  ideal A x a c d b + ideal A x a d b c + ideal A x a b c d

lemma div_jet (c d : Fin 4) :
    ∑ i, ∑ j, gInv A x i j • jet A x i j c d = ym A x c *ᵥ e (A x) d := by
  tensor_linear unfolding [jet, ym]

lemma fy_skew (b c : Fin 4) : fy A x b c = -fy A x c b := by
  rw [fy, fy, F_antisymm A x b c, Matrix.neg_mulVec]

variable {A x}

lemma jet_skew (ha : Regular A 2 x) (a b c d : Fin 4) :
    jet A x a b c d = -jet A x a c b d := by
  rw [jet, jet, nablaF_antisymm ha a b c, Matrix.neg_mulVec]

lemma cyc_jet [CurvatureAPI] (ha : Regular A 2 x) (a b c d : Fin 4) :
    jet A x a b c d + jet A x b c a d + jet A x c a b d = 0 := by
  unfold jet
  rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, bianchi ha, Matrix.zero_mulVec]

public lemma gInv_mul (ha : Regular A r x) :
    gInv A x * metric (A x) = 1 :=
  mat_inv_mul ha.good.det

/-- Trace over both pairs. -/
lemma div_idealL (ha : Regular A 2 x) :
    ∑ i, ∑ j, gInv A x i j • idealL A x i j =
      -∑ i, ∑ j, gInv A x i j • (ym A x i *ᵥ e (A x) j) := by
  tensor_linear unfolding [idealL, ideal] [div_jet A x, jet_skew ha, fy_skew A x,
    gInv_symm A x, isSymm_metric (A x)]

lemma curl_idealM [CurvatureAPI] (ha : Regular A 2 x) (a b c d : Fin 4) :
    idealM A x a b c d - idealM A x b a c d +
    idealM A x c a b d - idealM A x d a b c = 0 := by
  tensor_linear unfolding [idealM, ideal] [cyc_jet ha, jet_skew ha,
    fy_skew A x, isSymm_metric (A x)]

/-- This is the key four-dimensional identity: on the FY terms, the direct
contraction costs the dimension while the crossed contractions contribute
two units and the curl contributes two more. -/
lemma div_idealM [CurvatureAPI] (ha : Regular A 2 x) (c d : Fin 4) :
    (∑ i, ∑ j, gInv A x i j • idealM A x i j c d) -
      (idealL A x c d - idealL A x d c) =
      ym A x c *ᵥ e (A x) d - ym A x d *ᵥ e (A x) c := by
  tensor_linear unfolding [idealM, idealL, ideal]
    [div_jet A x, gInv_mul ha, jet_skew ha, fy_skew A x,
      gInv_symm A x, isSymm_metric (A x), cyc_jet ha]

/-- The error in the idealization; explicitly linear in `K`. -/
def fault (A : Conn) (x : V 4) (a b c d : Fin 4) : V 6 :=
  F A x b c *ᵥ evalOne (e (A x)) (contorsion (e (A x)) (K A x) a d) -
    sch A x a d • K A x b c

def actual (A : Conn) (x : V 4) (a b c d : Fin 4) : V 6 :=
  ideal A x a b c d + fault A x a b c d

def Fe (A : Conn) (d : Fin 4) := slot A (fun y => e (A y) d)

lemma diff_e (ha : Regular A 2 x) (d : Fin 4) :
    DifferentiableAt ℝ (fun y => e (A y) d) x :=
  differentiableAt_pi.mp ((cd_e ha.cd).differentiableAt (by decide)) d

lemma diff_Fe (ha : Regular A 2 x) (d : Fin 4) :
    DifferentiableAt ℝ (Fe A d) x :=
  diff_slot ha (diff_e ha d)

lemma slotD_e [GeometryAPI] (ha : Regular A 2 x) (a b c d : Fin 4) :
    slotD A (fun y => e (A y) d) x a b c =
      actual A x a b c d + ∑ j, Gamma A x j a d • Fe A j x b c := by
  have he := D_e (ha.of_le (by decide)) a d
  unfold toMetric at he
  rw [slotD, he]
  tensor_linear unfolding [actual, ideal, jet, fy, fault, K, Gamma, Fe, slot, evalOne]

lemma pd_Fe [GeometryAPI] (ha : Regular A 2 x) (a b c d : Fin 4) :
    pd a (Fe A d) x b c =
      actual A x a b c d + (∑ j, Gamma A x j a d • Fe A j x b c) -
      A x a *ᵥ Fe A d x b c +
      (∑ j, Gamma A x j a b • Fe A d x j c) +
      (∑ j, Gamma A x j a c • Fe A d x b j) := by
  rw [Fe, pd_slot ha (diff_e ha d), slotD_e ha]

lemma dK_eq (A : Conn) :
    dK A =
      fun x b c d => Fe A b x c d + Fe A c x d b + Fe A d x b c := rfl

lemma pd_dK [GeometryAPI] (ha : Regular A 2 x) (a b c d : Fin 4) :
    pd a (dK A) x b c d =
      idealM A x a b c d +
      (fault A x a c d b + fault A x a d b c + fault A x a b c d) -
      A x a *ᵥ dK A x b c d +
      (∑ j, Gamma A x j a b • dK A x j c d) +
      (∑ j, Gamma A x j a c • dK A x b j d) +
      (∑ j, Gamma A x j a d • dK A x b c j) := by
  rw [dK_eq]
  tangent_deriv (disch := exact diff_Fe ha)
  simp only [pd_Fe ha]
  tensor_linear unfolding [idealM, actual]

lemma L_eq (A : Conn) :
    L A = fun x c => ∑ i, ∑ j, gInv A x i j • Fe A j x i c := rfl

public lemma pd_gInv [CurvatureAPI] (ha : Regular A 1 x) (a i j : Fin 4) :
    pd a (gInv A) x i j =
      -(∑ l, Gamma A x i a l * gInv A x l j) -
       ∑ l, Gamma A x j a l * gInv A x i l := by
  unfold gInv
  have hg := ha.isMetricAt
  rw [pd_matrix_inv (hg.contDiffAt.differentiableAt one_ne_zero) hg.det_ne]
  tensor_linear unfolding [Coord.nabla, Gamma, gInv]
    [hg.nabla_metric, gInv_mul ha, hg.isSymm, gInv_symm A x]

lemma pd_L [CurvatureAPI] [GeometryAPI] (ha : Regular A 2 x) (a c : Fin 4) :
    pd a (L A) x c =
      idealL A x a c +
      (∑ i, ∑ j, gInv A x i j • fault A x a i c j) -
      A x a *ᵥ L A x c +
      (∑ j, Gamma A x j a c • L A x j) := by
  rw [L_eq]
  tangent_deriv
  · simp only [pd_Fe ha, pd_gInv (ha.of_le (by decide))]
    tensor_linear unfolding [idealL, actual]
  · exact (cd_gInv ha).differentiableAt (by decide)
  · exact diff_Fe ha

/-! ## Yang–Mills in exact vacuum -/

lemma zero_of_skew {a : Fiber} (ha : Good a) (I : V 6) (hI : pair I X ≠ 0)
    (J : Fiber) (sk : ∀ i, skew (J i))
    (hx : ∀ i, J i *ᵥ X = 0) (hi : ∀ i, J i *ᵥ I = 0)
    (hs : ∀ i j, J i *ᵥ e a j = J j *ᵥ e a i) :
    J = 0 := by
  -- J e has the thread-through symmetry, so all its horizontal
  -- components vanish. The pairing with I tests for the last component.
  have ha' (i j k) : pair (e a k) (J i *ᵥ e a j) = -pair (e a j) (J i *ᵥ e a k) := by
    rw [(sk i).pair_right, pair_comm]
  have hz (i j k) : pair (e a k) (J i *ᵥ e a j) = 0 := by
    apply eq_zero_of_neg_eq
    conv_lhs => rw [hs, ha', neg_neg, hs, ha', hs, ha', neg_neg]
  funext i
  apply ha.basis.skew_ext (sk i) skew_zero
  · rw [hx, Matrix.zero_mulVec]
  intro j
  rw [Matrix.zero_mulVec]
  have h := ha.basis.eq_smul (by rw [(sk i).pair_right, hx, pair_zero_left, neg_zero]) (hz i j)
  have h0 : pair I (J i *ᵥ e a j) = 0 := by
    rw [(sk i).pair_right, hi, pair_zero_left, neg_zero]
  rw [h, pair_smul_right] at h0
  rw [h, (mul_eq_zero.mp h0).resolve_right hI, zero_smul]

lemma K_zero (ha : Regular A 2 x) (hn : ∀ᶠ y in 𝓝 x, Normal A y) :
    nabK A x = 0 :=
  slotD_eq_zero ha (differentiableAt_const X) (hn.mono fun _ h => h.k)

lemma dK_zero [CurvatureAPI] (ha : Regular A 2 x) (hn : ∀ᶠ y in 𝓝 x, Normal A y) :
    dK A x = 0 := by
  funext a b c
  rw [← curl_K ha, K_zero ha hn]
  simp

lemma fault_zero (ha : K A x = 0) (a b c d : Fin 4) :
    fault A x a b c d = 0 := by
  have h : contorsion (e (A x)) (K A x) a d = 0 := by
    unfold contorsion
    rw [ha]
    simp only [Pi.zero_apply, pair_zero_right, sub_self, add_zero, zero_div]
    exact Matrix.mulVec_zero _
  rw [fault, h, ha]
  simp [evalOne_zero]

section

variable [CurvatureAPI] [GeometryAPI]

lemma symmetry (ha : Regular A 2 x) (hn : ∀ᶠ y in 𝓝 x, Normal A y) (i j : Fin 4) :
    ym A x i *ᵥ e (A x) j = ym A x j *ᵥ e (A x) i := by
  have hl : L A =ᶠ[𝓝 x] fun _ => 0 := hn.mono fun _ h => h.l
  have hm : dK A =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [ha.eventually (by decide), eventually_eventually_nhds.mpr hn]
    exact fun y => dK_zero
  have he := fault_zero hn.self_of_nhds.k
  have hl' (a b) : idealL A x a b = 0 := by
    simpa [he, hl.eq_of_nhds, hl.pd_eq, pd_const] using (pd_L ha a b).symm
  have hm' (a b) : idealM A x a b i j = 0 := by
    simpa [he, hm.eq_of_nhds, hm.pd_eq, pd_const] using (pd_dK ha a b i j).symm
  rw [← sub_eq_zero, ← div_idealM ha]
  simp [hl', hm']

lemma ym_of_normal {I : V 4 → V 6} (ha : Regular A 2 x)
    (hn : ∀ᶠ y in 𝓝 x, Normal A y)
    (hc : ContDiffAt ℝ 2 I x) (hp : ∀ᶠ y in 𝓝 x, D A I y = 0)
    (hne : pair (I x) X ≠ 0) :
    ym A x = 0 := by
  refine zero_of_skew ha.good (I x) hne _ (ym_skew ha) ?_ ?_ (symmetry ha hn)
  · intro i
    simpa [K_zero ha hn, hn.self_of_nhds.l] using (div_K (A := A) (x := x) i).symm
  · intro i
    have h : slot A I =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ha.eventually (by decide), hc.eventually (by decide),
        eventually_eventually_nhds.mpr hp] with y hay hcy hpy
      funext a b
      exact F_mulVec_of_parallel (hay.cd.differentiableAt (by decide)) hcy hpy a b
    have h' := slotD_eq_zero ha (hc.differentiableAt (by decide)) h
    simpa [h', hp.self_of_nhds] using (div_slot (A := A) (x := x) (I := I) i).symm

public theorem provider [GaugeAPI] : YMAPI where
  bianchi := bianchi
  ym_cd ha := cd_ym ha
  ym_skew := ym_skew
  reduced_skew := reduced_skew
  reduced_congr := reduced_congr
  reduced_pullback := reduced_pullback
  reduced_boost := reduced_boost
  ym_vanish {A x I} ha hx := by
    have hc := (cd_ym (r := 0) ha).continuousAt
    by_contra h
    rcases ((mem_closure_iff_frequently.mp hx).and_eventually
      ((ha.eventually (by decide)).and (hc.eventually_ne h))).exists with
      ⟨y, hy, hay, hne⟩
    have hs : ∀ᶠ z in 𝓝 y, Normal A z ∧ ContDiffAt ℝ 2 I z ∧
        D A I z = 0 ∧ pair (I z) X ≠ 0 :=
      mem_interior_iff_mem_nhds.mp hy
    exact hne (ym_of_normal hay (hs.mono fun _ h => h.1) hs.self_of_nhds.2.1
      (hs.mono fun _ h => h.2.2.1) hs.self_of_nhds.2.2.2)

end

/-! ## Covariant conservation of the current

In raised indices the metric dependence of the divergence of an
alternating form is just via the density connection, which is flat.
For the divergence of the current we have double divergence of `F`;
antisymmetrizing the derivatives leaves only the gauge curvature term,
and this vanishes here: `[F_ab, F^{ab}] = 0`.
-/

def trace (A : Conn) (x : V 4) (i : Fin 4) : ℝ := ∑ j, Gamma A x j i j

lemma cd_trace (ha : Regular A 2 x) : ContDiffAt ℝ 1 (trace A) x := by
  have := cd_Gamma (r := 1) ha
  unfold trace
  smooth_at

lemma trace_closed [CurvatureAPI] (ha : Regular A 2 x) (i j : Fin 4) :
    pd i (trace A) x j = pd j (trace A) x i := by
  let g := toMetric A
  have h : ∑ a, Coord.riemannUp g x a a i j = 0 := calc
    _ = ∑ a, ∑ b, gInv A x a b * Coord.riemann g x b a i j := by
      unfold g toMetric
      tensor_linear unfolding [Coord.riemann] [gInv_mul ha]
    _ = 0 := by
      have hg : Coord.IsMetricAt 2 g x := ha.isMetricAt
      tensor_linear [hg.riemann_skew_left, gInv_symm A x]
  unfold g toMetric at h
  unfold trace
  tangent_deriv
  · unfold Gamma
    tensor_linear unfolding [Coord.riemannUp] [h]
  exact (cd_Gamma (r := 1) ha).differentiableAt one_ne_zero

/-- Gauge and density terms of the derivative (conjugating by
the volume density amounts to adding the trace connection). -/
def d (A : Conn) (i : Fin 4) (s : V 4 → Mat 6 6) (x : V 4) : Mat 6 6 :=
  pd i s x + A x i * s x - s x * A x i + trace A x i • s x

lemma diff_d (ha : Regular A 2 x) (hs : ContDiffAt ℝ 2 s x) (i : Fin 4) :
    DifferentiableAt ℝ (d A i s) x := by
  have := cd_trace ha
  have := ha.cd
  unfold d
  apply ContDiffAt.differentiableAt_one
  smooth_at; decide

lemma d_comm [CurvatureAPI] (ha : Regular A 2 x) (hs : ContDiffAt ℝ 2 s x) (i j : Fin 4) :
    d A i (d A j s) x - d A j (d A i s) x =
      F A x i j * s x - s x * F A x i j := by
  have := ha.cd
  have := cd_trace ha
  unfold d
  tangent_deriv (disch := apply ContDiffAt.differentiableAt_one; smooth_at; try decide)
  tensor_linear unfolding [F] [pd_comm hs, trace_closed ha]

/-- Curvature, indices raised. -/
def upper (A : Conn) (a b : Fin 4) (x : V 4) : Mat 6 6 :=
  ∑ i, ∑ j, (gInv A x a i * gInv A x b j) • F A x i j

lemma upper_skew (A : Conn) (a b : Fin 4) :
    upper A a b = fun y => -upper A b a y := by
  funext y
  tensor_linear unfolding [upper] [F_antisymm A y]

lemma cd_upper (ha : Regular A (r+1) x) (a b : Fin 4) :
    ContDiffAt ℝ r (upper A a b) x := by
  have := cd_F ha.cd
  have := cd_gInv ha
  unfold upper
  smooth_at; exact le_self_add

lemma d_upper_skew (ha : Regular A 2 x) (i a b : Fin 4) :
    d A i (upper A a b) x = -d A i (upper A b a) x := by
  rw [upper_skew A a b]
  unfold d
  tangent_deriv
  · tensor_linear
  exact (cd_upper (r := 1) ha b a).differentiableAt one_ne_zero

/-- Current, index raised. -/
def raised (A : Conn) (a : Fin 4) (x : V 4) : Mat 6 6 :=
  ∑ j, gInv A x a j • ym A x j

lemma raised_eq [CurvatureAPI] (ha : Regular A 2 x) (a : Fin 4) :
    raised A a x = ∑ i, d A i (upper A i a) x := by
  have ha' : Regular A 1 x := ha.of_le (by decide)
  unfold d upper
  tangent_deriv
  · simp only [pd_gInv ha']
    tensor_linear unfolding [raised, ym, nablaF, trace]
      [Gamma_symm ha', F_antisymm A x, gInv_symm A x]
  · exact (cd_gInv ha').differentiableAt one_ne_zero
  · exact diff_F ha

variable [CurvatureAPI]

lemma d_raised (ha : Regular A 3 x) (a : Fin 4) :
    d A a (raised A a) x =
      (2 : ℝ)⁻¹ • ∑ i, (d A a (d A i (upper A i a)) x - d A a (d A i (upper A a i)) x) := by
  have ha' : Regular A 2 x := ha.of_le (by decide)
  have h : raised A a =ᶠ[𝓝 x] fun y =>
      (2 : ℝ)⁻¹ • ∑ i, (d A i (upper A i a) y - d A i (upper A a i) y) := by
    filter_upwards [ha'.eventually (by decide)] with y hy
    rw [raised_eq hy]
    tensor_linear [d_upper_skew hy]
  rw [d, h.eq_of_nhds, h.pd_eq]
  tangent_deriv (disch := intros; exact diff_d ha' (cd_upper ha _ _) _)
  simp only [d.eq_1 A a]
  tensor_linear

lemma div_raised (ha : Regular A 3 x) :
    ∑ i, d A i (raised A i) x = 0 := by
  calc
    _ = (2 : ℝ)⁻¹ • ∑ i, ∑ j, (d A i (d A j (upper A j i)) x -
        d A j (d A i (upper A j i)) x) := by
      tensor_linear [d_raised ha]
    _ = 0 := by
      simp only [d_comm (ha.of_le (by decide)) (cd_upper ha _ _)]
      tensor_linear unfolding [upper] [gInv_symm A x]

/-- The current has zero covariant divergence. -/
lemma conserved (ha : Regular A 3 x) :
    ∑ i, ∑ j, gInv A x i j • (pd i (ym A) x j +
      (A x i * ym A x j - ym A x j * A x i - ∑ k, Gamma A x k i j • ym A x k)) = 0 := by
  have ha' : Regular A 1 x := ha.of_le (by decide)
  rw [← div_raised ha]
  unfold d raised
  tangent_deriv
  · simp only [pd_gInv ha']
    tensor_linear unfolding [trace] [Gamma_symm ha']
  · exact (cd_gInv ha').differentiableAt one_ne_zero
  · exact (cd_ym (r := 1) ha).differentiableAt one_ne_zero

end Cartan.YM
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cartan.YM.provider

/-!
# Subsidiary system

Propagation of the constraints for the reduced Cartan equations on a
region bounded by an incoming characteristic cone. All systems here are
regular; in particular, they don't use divided curvature.

1. The gauge field H satisfies a homogeneous wave equation thanks to
   covariant conservation of the current. Thus it vanishes and we have
   an actual Yang–Mills solution.
2. Normality errors satisfy a closed Dirac system, so they vanish.
3. A tractor parallel along radial rays satisfies the full parallel
   tractor equation by Maxwell uniqueness with radial transport.

We apply the geometric identities from the first part of the file and
the three energy lemmas in `EnergyAPI`, keeping track of the lower order
terms just by local O-bounds as required there.
-/

section
namespace NP.Subsidiary

open Cartan Cartan.YM _root_.Set _root_.Filter Forms Asymptotics
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Bookkeeping -/

variable {A : Conn} {H : V 4 → Mat 6 6} {I : V 4 → V 6}
variable {S : Set (V 4)} {x : V 4} {E : Type}

/-- Bundle up the comparison function for a local O-bound. -/
structure Rate (S : Set (V 4)) (x : V 4) where
  {Z : Type}
  [normed : NormedAddCommGroup Z]
  [space : NormedSpace ℝ Z]
  w : V 4 → Z

attribute [local instance] Rate.normed Rate.space

def Rate.B (r : Rate S x) [NormedAddCommGroup E] (f : V 4 → E) : Prop :=
  f =O[𝓝[S] x] r.w

variable {r : Rate S x}

namespace Rate.B

variable {D ι : Type} [NormedAddCommGroup E] [NormedAddCommGroup D] [Fintype ι]
variable {f g : V 4 → E}

lemma refl [NormedSpace ℝ E] (S : Set (V 4)) (x : V 4) (u : V 4 → E) :
    (Rate.mk (S := S) (x := x) u).B u :=
  isBigO_refl _ _

lemma eqn (h : r.B f) (e : ∀ y ∈ S, f y = g y) : r.B g :=
  IsBigO.congr' h (eventually_mem_nhdsWithin.mono e) EventuallyEq.rfl

lemma add (hf : r.B f) (hg : r.B g) : r.B (fun y => f y + g y) := IsBigO.add hf hg
lemma sub (hf : r.B f) (hg : r.B g) : r.B (fun y => f y - g y) := IsBigO.sub hf hg
lemma neg (hf : r.B f) : r.B (fun y => -f y) := IsBigO.neg_left hf

lemma fst {p : V 4 → E × D} (h : r.B p) : r.B (fun y => (p y).1) :=
  (IsBigO.of_bound' (Eventually.of_forall fun _ => norm_fst_le _)).trans h

lemma snd {p : V 4 → E × D} (h : r.B p) : r.B (fun y => (p y).2) :=
  (IsBigO.of_bound' (Eventually.of_forall fun _ => norm_snd_le _)).trans h

lemma pi {p : V 4 → ι → E} (h : ∀ i, r.B (fun y => p y i)) : r.B p :=
  isBigO_pi.mpr h

lemma get {p : V 4 → ι → E} (h : r.B p) (i : ι) : r.B (fun y => p y i) :=
  isBigO_pi.mp h i

lemma sum {p : ι → V 4 → E} (h : ∀ i, r.B (p i)) : r.B (fun y => ∑ i, p i y) :=
  IsBigO.fun_sum fun i _ => h i

lemma scale [NormedSpace ℝ E] (hf : r.B f) {c : V 4 → ℝ} (hc : ContinuousAt c x) :
    r.B (fun y => c y • f y) :=
  ((hc.continuousWithinAt.tendsto.isBigO_one ℝ).smul hf).congr_right fun _ => one_smul ..

variable {n m : ℕ} {M : V 4 → Mat n m}

lemma matrix (h : ∀ i j, r.B (fun y => M y i j)) : r.B M :=
  pi fun i => pi (h i)

lemma entry (h : r.B M) (i : Fin n) (j : Fin m) : r.B (fun y => M y i j) :=
  (h.get i).get j

lemma mv {v : V 4 → V m} (h : r.B v) (hc : ContinuousAt M x) :
    r.B (fun y => M y *ᵥ v y) :=
  pi fun i => sum fun j => (h.get j).scale (hc.matrix_elem i j)

lemma bracket {B P : V 4 → Mat n n} (h : r.B P) (hc : ContinuousAt B x) :
    r.B (fun y => B y * P y - P y * B y) := by
  refine matrix fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  refine sub (sum fun k => ?_) (sum fun k => ?_)
  · exact (h.entry k j).scale (hc.matrix_elem i k)
  · exact ((h.entry i k).scale (hc.matrix_elem k j)).eqn fun _ _ => mul_comm ..

lemma radial [NormedSpace ℝ E] (v : Fin 4 → V 4 → E) (h : ∀ i, r.B (v i)) :
    (fun y => ∑ i, y i • v i y) =O[𝓝[S] x] fun y => ‖y‖ • r.w y :=
  IsBigO.fun_sum fun i _ =>
    (IsBigO.of_norm_le fun y => norm_le_pi_norm y i).smul (h i)

end Rate.B

structure Setup (A : Conn) (S : Set (V 4)) : Prop where
  base : EnergyBase S (toMetric A)
  cuts : S ⊆ closure {y ∈ interior S | ∃ c, Cut S (toMetric A) c ∧ 0 < c y}
  reg' : ∀ y ∈ S, Regular A ∞ y

namespace Setup

variable (h : Setup A S)
include h

lemma zero [NormedAddCommGroup E] {f : V 4 → E}
    (hz : ∀ y ∈ interior S, ∀ c, Cut S (toMetric A) c → 0 < c y → f y = 0)
    (hx : x ∈ S) (hc : ContinuousAt f x) : f x = 0 := by
  by_contra hn
  obtain ⟨y, ⟨hy, c, hc, hy'⟩, hne⟩ :=
    ((mem_closure_iff_frequently.mp (h.cuts hx)).and_eventually (hc.eventually_ne hn)).exists
  exact hne (hz y hy c hc hy')

lemma pd_zero [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hz : ∀ y ∈ S, f y = 0)
    (hx : x ∈ S) (hc : ContDiffAt ℝ 1 f x) (i : Fin 4) : pd i f x = 0 := by
  refine h.zero (fun y hy _ _ _ => ?_) hx ?_
  · have he : f =ᶠ[𝓝 y] fun _ => 0 := Eventually.mono (mem_interior_iff_mem_nhds.mp hy) hz
    rw [he.pd_eq, pd_const]
  · exact (hc.pd (m := 0) i (by decide)).continuousAt

lemma reg (hx : x ∈ S) : Regular A 2 x :=
  (h.reg' x hx).of_le (by decide)

lemma cA (hx : x ∈ S) (i) : ContinuousAt (fun y => A y i) x :=
  continuousAt_pi.mp (h.reg hx).cd.continuousAt i

lemma cF (hx : x ∈ S) (i j) : ContinuousAt (fun y => F A y i j) x :=
  continuousAt_pi.mp (continuousAt_pi.mp (diff_F (h.reg hx)).continuousAt i) j

lemma cg (hx : x ∈ S) (i j) : ContinuousAt (fun y => gInv A y i j) x :=
  (cd_gInv (h.reg hx)).continuousAt.matrix_elem i j

lemma cG (hx : x ∈ S) (i a b) : ContinuousAt (fun y => Gamma A y i a b) x := by
  have hc := (cd_Gamma (r := 1) (h.reg hx)).continuousAt
  exact continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp hc i) a) b

lemma Gterm [NormedAddCommGroup E] [NormedSpace ℝ E] (hx : x ∈ S) (a b)
    {f : Fin 4 → V 4 → E} (hf : ∀ j, r.B (f j)) :
    r.B (fun y => ∑ j, Gamma A y j a b • f j y) :=
  Rate.B.sum fun j => (hf j).scale (h.cG hx j a b)

lemma contract [NormedAddCommGroup E] [NormedSpace ℝ E] (hx : x ∈ S)
    {f : Fin 4 → Fin 4 → V 4 → E} (hf : ∀ i j, r.B (f i j)) :
    r.B (fun y => ∑ i, ∑ j, gInv A y i j • f i j y) :=
  Rate.B.sum fun i => Rate.B.sum fun j => (hf i j).scale (h.cg hx i j)

end Setup

/-! ## Wave equation and restoration of Yang–Mills -/

structure Reduced (A : Conn) (S : Set (V 4)) (H : V 4 → Mat 6 6)
    : Prop extends Setup A S where
  cd : ∀ y ∈ S, ContDiffAt ℝ ∞ H y
  eqn : ∀ y ∈ S, reduced A H y = 0
  boundary : ∀ y ∈ S, rad (sp y) = y 0 → H y = 0

namespace Reduced

/-- Connection terms when differentiating an adjoint one-form. -/
def error (A : Conn) (p : Fiber) (x : V 4) (i j : Fin 4) : Mat 6 6 :=
  A x i * p j - p j * A x i - ∑ k, Gamma A x k i j • p k

variable (h : Reduced A S H)
include h

lemma curl_id [CurvatureAPI] (hx : x ∈ S) (i j : Fin 4) :
    pd i (adD A H) x j - pd j (adD A H) x i =
      (F A x i j * H x - H x * F A x i j)
      - error A (adD A H x) x i j + error A (adD A H x) x j i := by
  have hs := (h.cd x hx).of_le (show 2 ≤ (∞ : ℕ∞ω) from by decide)
  have := (h.reg hx).cd
  simp only [error, Gamma_symm ((h.reg hx).of_le (by decide))]
  unfold adD
  tangent_deriv (disch := intros; apply ContDiffAt.differentiableAt_one; smooth_at; try decide)
  tensor_linear unfolding [F] [pd_comm hs]

lemma cd_p (hx : x ∈ S) : ContDiffAt ℝ ∞ (adD A H) x :=
  cd_adD (h.reg' x hx) (h.cd x hx)

lemma pd_relation (hx : x ∈ S) (i : Fin 4) :
    pd i (ym A) x + pd i (adD A H) x = 0 := by
  have hc := cd_ym (r := ∞) (h.reg' x hx)
  have hc' := h.cd_p hx
  have he := h.pd_zero (f := fun y => ym A y + adD A H y) h.eqn hx
    ((hc.add hc').of_le (by decide)) i
  rw [pd_fun_add (hc.differentiableAt (by decide)) (hc'.differentiableAt (by decide))] at he
  exact he

lemma relation (hx : x ∈ S) : ym A x = -adD A H x :=
  eq_neg_of_add_eq_zero_left (h.eqn x hx)

lemma div_id [CurvatureAPI] (hx : x ∈ S) :
    (∑ i, ∑ j, gInv A x i j • pd i (adD A H) x j) =
      -(∑ i, ∑ j, gInv A x i j • error A (adD A H x) x i j) := by
  have hc := conserved ((h.reg' x hx).of_le (by decide))
  have hp (i) : pd i (ym A) x = -pd i (adD A H) x :=
    eq_neg_of_add_eq_zero_left (h.pd_relation hx i)
  simp only [h.relation hx, hp] at hc
  tensor_linear unfolding [error] [hc]

lemma error_bound (hx : x ∈ S) (hp : r.B (adD A H)) (i j) :
    r.B (fun y => error A (adD A H y) y i j) :=
  ((hp.get j).bracket (h.cA hx i)).sub (h.Gterm hx i j hp.get)

lemma curl_bound [CurvatureAPI] (hx : x ∈ S) (hs : r.B H) (hp : r.B (adD A H)) (i j) :
    r.B (fun y => pd i (adD A H) y j - pd j (adD A H) y i) :=
  (((hs.bracket (h.cF hx i j)).sub (h.error_bound hx hp i j)).add
    (h.error_bound hx hp j i)).eqn fun _ hy => (h.curl_id hy i j).symm

lemma div_bound [CurvatureAPI] (hx : x ∈ S) (hp : r.B (adD A H)) :
    r.B (fun y => ∑ i, ∑ j, gInv A y i j • pd i (adD A H) y j) :=
  (h.contract hx (h.error_bound hx hp)).neg.eqn fun _ hy => (h.div_id hy).symm

/-- Flatten to match the form notation. -/
def field (H : V 4 → Mat 6 6) (x : V 4) : Form0 (Fin 6 × Fin 6) :=
  fun k => H x k.1 k.2

def grad (A : Conn) (H : V 4 → Mat 6 6) (x : V 4) : Form1 (Fin 6 × Fin 6) :=
  fun i k => adD A H x i k.1 k.2

lemma pd_field (hx : x ∈ S) (i k) :
    pd i (field H) x k = pd i H x k.1 k.2 := by
  unfold field
  tangent_deriv
  · rfl
  exact (h.cd x hx).differentiableAt (by decide)

lemma pd_grad (hx : x ∈ S) (i j k) :
    pd i (grad A H) x j k = pd i (adD A H) x j k.1 k.2 := by
  unfold grad
  tangent_deriv
  · rfl
  exact (h.cd_p hx).differentiableAt (by decide)

omit h in
lemma unflatten (hu : r.B (field H)) : r.B H :=
  Rate.B.matrix fun i j => hu.get (i, j)

omit h in
lemma unflatten_grad (hp : r.B (grad A H)) : r.B (adD A H) :=
  Rate.B.pi fun i => Rate.B.matrix fun j k => (hp.get i).get (j, k)

lemma grad_bound (hx : x ∈ S) (hu : r.B (field H)) (i) :
    r.B (fun y => pd i (field H) y - grad A H y i) := by
  apply Rate.B.pi
  intro k
  refine ((((unflatten hu).bracket (h.cA hx i)).entry k.1 k.2).neg).eqn fun y hy => ?_
  simp only [Pi.sub_apply, h.pd_field hy, grad, adD, Matrix.add_apply, Matrix.sub_apply]
  abel

variable [CurvatureAPI]

lemma curl (hx : x ∈ S) (hu : r.B (field H)) (hp : r.B (grad A H)) :
    r.B (d1 (grad A H)) :=
  Rate.B.pi fun i => Rate.B.pi fun j => Rate.B.pi fun k =>
    ((h.curl_bound hx (unflatten hu) (unflatten_grad hp) i j).entry k.1 k.2).eqn
      fun _ hy => by rw [d1, Pi.sub_apply, h.pd_grad hy, h.pd_grad hy]; rfl

lemma div (hx : x ∈ S) (hp : r.B (grad A H)) :
    r.B (div1 (toMetric A) (grad A H)) :=
  Rate.B.pi fun k =>
    ((h.div_bound hx (unflatten_grad hp)).entry k.1 k.2).eqn fun _ hy => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, div1, Finset.sum_apply, Pi.smul_apply,
        h.pd_grad hy]
      rfl

lemma bounds : WaveBounds S (toMetric A) (field H) (grad A H) where
  du y hy := by
    have := h.cd y hy
    unfold field
    apply ContDiffAt.differentiableAt_one
    smooth_at; decide
  dp _ hy := by
    have := h.cd_p hy
    unfold grad
    apply ContDiffAt.differentiableAt_one
    smooth_at; decide
  boundary y hy hb := by
    unfold field
    rw [h.boundary y hy hb]
    rfl
  grad y hy i := h.grad_bound hy (Rate.B.refl S y (field H)) i
  curl y hy :=
    have h0 := Rate.B.refl S y (fun z => (field H z, grad A H z))
    h.curl hy h0.fst h0.snd
  div y hy := h.div hy (Rate.B.refl S y (fun z => (field H z, grad A H z))).snd

lemma vanish [EnergyAPI] (hx : x ∈ S) : H x = 0 ∧ ym A x = 0 := by
  constructor
  · refine h.zero (fun y hy c hc hpos => ?_) hx (h.cd x hx).continuousAt
    funext i j
    exact congrFun (EnergyAPI.wave h.base hc h.bounds y (interior_subset hy) hpos).1 (i, j)
  · rw [h.relation hx, neg_eq_zero]
    refine h.zero (fun y hy c hc hpos => ?_) hx (h.cd_p hx).continuousAt
    funext i j k
    exact congrFun (congrFun
      (EnergyAPI.wave h.base hc h.bounds y (interior_subset hy) hpos).2 i) (j, k)

end Reduced

/-! ## Maxwell bounds

We use two applications of Maxwell estimates for `slot`, curvature
applied to a tractor. Here we give bounds for the principal curl and
divergence in terms of the corresponding covariant expressions from
`YM`. -/

structure Clean (A : Conn) (S : Set (V 4)) : Prop extends Setup A S where
  eqn : ∀ y ∈ S, ym A y = 0

namespace Clean

variable (h : Clean A S)
include h

lemma slot_error (hx : x ∈ S) (hd : ∀ y ∈ S, DifferentiableAt ℝ I y)
    (hf : r.B (slot A I)) (i a b) :
    r.B (fun y => pd i (slot A I) y a b - slotD A I y i a b) :=
  (((((hf.get a).get b).mv (h.cA hx i)).neg.add
      (h.Gterm hx i a fun j => (hf.get j).get b)).add
      (h.Gterm hx i b (hf.get a).get)).eqn fun y hy => by
    rw [pd_slot (h.reg hy) (hd y hy)]
    abel

lemma slot_curl (hx : x ∈ S) (hd : ∀ y ∈ S, DifferentiableAt ℝ I y)
    (hf : r.B (slot A I))
    (hc : ∀ a b c, r.B (fun y =>
      slotD A I y a b c + slotD A I y b c a + slotD A I y c a b)) :
    r.B (d2 (slot A I)) := by
  have he := h.slot_error hx hd hf
  refine Rate.B.pi fun a => Rate.B.pi fun b => Rate.B.pi fun c =>
    ((((he a b c).add (he b c a)).add (he c a b)).add (hc a b c)).eqn fun _ _ => ?_
  rw [d2]
  abel

lemma slot_div (hx : x ∈ S) (hd : ∀ y ∈ S, DifferentiableAt ℝ I y)
    (hf : r.B (slot A I))
    (ht : ∀ b, r.B (fun y => ∑ i, ∑ j, gInv A y i j • slotD A I y i j b)) :
    r.B (div2 (toMetric A) (slot A I)) := by
  refine Rate.B.pi fun b =>
    ((h.contract hx (fun i j => h.slot_error hx hd hf i j b)).add (ht b)).eqn fun _ _ => ?_
  simp only [smul_sub, Finset.sum_sub_distrib, sub_add_cancel, div2, Finset.sum_apply,
    Pi.smul_apply]
  rfl

/-! ## Normality -/

lemma curlK [CurvatureAPI] (hx : x ∈ S) (hk : r.B (K A)) (hm : r.B (dK A)) :
    r.B (d2 (K A)) :=
  h.slot_curl hx (fun _ _ => differentiableAt_const X) hk fun a b c =>
    (((hm.get a).get b).get c).eqn fun _ hy => (curl_K (h.reg hy) a b c).symm

lemma divK (hx : x ∈ S) (hk : r.B (K A)) (hl : r.B (L A)) :
    r.B (div2 (toMetric A) (K A)) :=
  h.slot_div hx (fun _ _ => differentiableAt_const X) hk fun b =>
    (hl.get b).eqn fun y hy => by simpa [h.eqn y hy, nabK] using (div_K (A := A) (x := y) b).symm

lemma fault_bound (hx : x ∈ S) (hk : r.B (K A)) (a b c d) :
    r.B (fun y => fault A y a b c d) := by
  have ce := (cd_e (h.reg hx).cd).continuousAt
  have ce' (i j) := continuousAt_pi.mp (continuousAt_pi.mp ce i) j
  have cs := (cd_sch (k := 1) (h.reg hx).cd (h.reg hx).good.det).continuousAt
  have cg := (cd_gInv (h.reg hx)).continuousAt
  have hp (i j k) : r.B (fun y => pair (e (A y) i) (K A y j k)) :=
    Rate.B.sum fun l =>
      ((((hk.get j).get k).mv (continuousAt_const (y := tau))).get l).scale (ce' i l)
  have ht : r.B (fun y => contorsion (e (A y)) (K A y) a d) := by
    unfold contorsion
    refine Rate.B.mv (Rate.B.pi fun l => ?_) cg
    exact ((((hp l a d).sub (hp a d l)).add (hp d l a)).scale
      (continuousAt_const (y := (2 : ℝ)⁻¹))).eqn fun _ _ => (inv_mul_eq_div ..)
  have he : r.B (fun y => evalOne (e (A y)) (contorsion (e (A y)) (K A y) a d)) := by
    refine Rate.B.sum fun j => Rate.B.pi fun i => ?_
    exact ((ht.get j).scale (ce' j i)).eqn fun _ _ => mul_comm ..
  exact (he.mv (h.cF hx b c)).sub (((hk.get b).get c).scale (cs.matrix_elem a d))

section

variable [GeometryAPI]

lemma errL [CurvatureAPI] (hx : x ∈ S) (hk : r.B (K A)) (hl : r.B (L A)) (a c) :
    r.B (fun y => pd a (L A) y c - idealL A y a c) := by
  have hf := h.contract hx fun i j => h.fault_bound hx hk a i c j
  exact ((hf.sub ((hl.get c).mv (h.cA hx a))).add
    (h.Gterm hx a c hl.get)).eqn fun _ hy => by rw [pd_L (h.reg hy)]; abel

lemma errM (hx : x ∈ S) (hk : r.B (K A)) (hm : r.B (dK A)) (a b c d) :
    r.B (fun y => pd a (dK A) y b c d - idealM A y a b c d) := by
  have m (i j k) := ((hm.get i).get j).get k
  have f := h.fault_bound hx hk a
  have hf := (((f c d b).add (f d b c)).add (f b c d)).sub ((m b c d).mv (h.cA hx a))
  exact (((hf.add (h.Gterm hx a b (m · c d))).add (h.Gterm hx a c (m b · d))).add
    (h.Gterm hx a d (m b c))).eqn fun _ hy => by rw [pd_dK (h.reg hy)]; abel

variable [CurvatureAPI]

lemma divL (hx : x ∈ S) (hk : r.B (K A)) (hl : r.B (L A)) :
    r.B (div1 (toMetric A) (L A)) :=
  (h.contract hx (h.errL hx hk hl)).eqn fun y hy => by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [div_idealL (h.reg hy)]
    simp [h.eqn y hy]
    rfl

lemma curlM (hx : x ∈ S) (hk : r.B (K A)) (hm : r.B (dK A)) : r.B (d3 (dK A)) := by
  refine Rate.B.pi fun a => Rate.B.pi fun b => Rate.B.pi fun c => Rate.B.pi fun d => ?_
  have e := h.errM hx hk hm
  refine ((((e a b c d).sub (e b a c d)).add (e c a b d)).sub (e d a b c)).eqn fun y hy => ?_
  rw [d3]
  conv_rhs => rw [← sub_zero (_ - pd d (dK A) y a b c), ← curl_idealM (h.reg hy) a b c d]
  abel

lemma divM (hx : x ∈ S) (hk : r.B (K A)) (hl : r.B (L A)) (hm : r.B (dK A)) :
    r.B (fun y => div3 (toMetric A) (dK A) y - d1 (L A) y) := by
  refine Rate.B.pi fun c => Rate.B.pi fun d => ?_
  have hm' := h.contract hx fun i j => h.errM hx hk hm i j c d
  refine (hm'.sub ((h.errL hx hk hl c d).sub (h.errL hx hk hl d c))).eqn fun y hy => ?_
  have he : (∑ i, ∑ j, gInv A y i j • idealM A y i j c d) =
      idealL A y c d - idealL A y d c :=
    sub_eq_zero.mp (by rw [div_idealM (h.reg hy)]; simp [h.eqn y hy])
  simp only [smul_sub, Finset.sum_sub_distrib, he, div3, Pi.sub_apply, d1, Finset.sum_apply,
    Pi.smul_apply]
  unfold gInv toMetric
  abel

end

lemma diffK (hx : x ∈ S) : DifferentiableAt ℝ (K A) x :=
  (cd_K (k := 1) (h.reg hx).cd).differentiableAt one_ne_zero

lemma diffL (hx : x ∈ S) : DifferentiableAt ℝ (L A) x :=
  (cd_L (k := 1) (h.reg hx).cd (h.reg hx).good.det).differentiableAt one_ne_zero

lemma diffM (hx : x ∈ S) : DifferentiableAt ℝ (dK A) x := by
  unfold dK
  have := cd_F (k := 1) (h.reg hx).cd
  have := cd_e (h.reg hx).cd
  apply ContDiffAt.differentiableAt_one
  smooth_at; decide

omit h in
lemma altM (A : Conn) (x : V 4) : alt3 (dK A x) := by
  constructor
  · intro i j
    funext k
    tensor_linear unfolding [dK] [F_antisymm A x]
  · intro i j k
    tensor_linear unfolding [dK] [F_antisymm A x]

lemma normal [GeometryAPI] [CurvatureAPI] [EnergyAPI]
    (hb : ∀ y ∈ S, rad (sp y) = y 0 → Normal A y ∧ dK A y = 0)
    (hx : x ∈ S) : Normal A x := by
  have r0 (z) := Rate.B.refl S z (fun y => (K A y, L A y, dK A y))
  have k (z) := (r0 z).fst
  have l (z) := (r0 z).snd.fst
  have m (z) := (r0 z).snd.snd
  have hf : FormBounds S (toMetric A) (K A) (L A) (dK A) := {
    df := fun _ => h.diffK
    dl := fun _ => h.diffL
    dm := fun _ => h.diffM
    boundary := fun y hy he =>
      let p := hb y hy he
      ⟨p.1.k, p.1.l, p.2⟩
    af := fun _ _ => .of_forall (fun y => slot_skew A (fun _ => X) y)
    am := fun _ _ => .of_forall (altM A)
    curlF := fun z hz => h.curlK hz (k z) (m z)
    divF := fun z hz => h.divK hz (k z) (l z)
    divL := fun z hz => h.divL hz (k z) (l z)
    curlM := fun z hz => h.curlM hz (k z) (m z)
    divM := fun z hz => h.divM hz (k z) (l z) (m z)
  }
  constructor
  · exact h.zero (fun y hy _ hc hp =>
      (EnergyAPI.forms h.base hc hf y (interior_subset hy) hp).1)
      hx (h.diffK hx).continuousAt
  · exact h.zero (fun y hy _ hc hp =>
      (EnergyAPI.forms h.base hc hf y (interior_subset hy) hp).2.1)
      hx (h.diffL hx).continuousAt

end Clean

/-! ## Parallel scale -/

structure Radial (A : Conn) (S : Set (V 4)) (I : V 4 → V 6) : Prop extends Clean A S where
  cd : ∀ y ∈ S, ContDiffAt ℝ 2 I y
  radial : ∀ y ∈ S, evalOne (D A I y) y = 0

namespace Radial

variable (h : Radial A S I)
include h

lemma diff (y) (hy : y ∈ S) : DifferentiableAt ℝ I y :=
  (h.cd y hy).differentiableAt (by decide)

lemma cdDI (hx : x ∈ S) : ContDiffAt ℝ 1 (D A I) x :=
  cd_D ((h.reg hx).cd.of_le (by decide)) (h.cd x hx)

lemma diffDI (hx : x ∈ S) : DifferentiableAt ℝ (D A I) x :=
  (h.cdDI hx).differentiableAt one_ne_zero

lemma radial_deriv (hx : x ∈ S) (i : Fin 4) :
    D A I x i + ∑ j, x j • pd i (D A I) x j = 0 := by
  have := h.cdDI hx
  have he := h.pd_zero (f := fun y => ∑ j, y j • D A I y j)
    h.radial hx (by smooth_at) i
  tangent_deriv (disch := exact h.diffDI hx) at he
  simpa [Finset.sum_add_distrib, Pi.single_apply, ite_smul] using he

lemma comm (hx : x ∈ S) (j i : Fin 4) :
    pd j (D A I) x i + A x j *ᵥ D A I x i -
      (pd i (D A I) x j + A x i *ᵥ D A I x j) = slot A I x j i := by
  rw [← pd_apply (h.diffDI hx) i, ← pd_apply (h.diffDI hx) j]
  exact D_comm ((h.reg hx).cd.differentiableAt (by decide)) (h.cd x hx) j i

lemma radial_eq (hx : x ∈ S) (i : Fin 4) :
    (D A I x + fderiv ℝ (D A I) x x) i =
      ∑ j, x j • (slot A I x j i - A x j *ᵥ D A I x i) := by
  rw [fderiv_apply_eq_sum_pd]
  tensor_linear unfolding [evalOne] [h.radial_deriv hx i, h.radial x hx, h.comm hx]

lemma transport (hf : r.B (slot A I)) (hd : r.B (D A I)) (hx : x ∈ S) :
    (fun y => D A I y + fderiv ℝ (D A I) y y) =O[𝓝[S] x]
      (fun y => ‖y‖ • r.w y) := by
  refine isBigO_pi.mpr fun i => ?_
  have hb := Rate.B.radial _ fun j => ((hf.get j).get i).sub ((hd.get i).mv (h.cA hx j))
  exact hb.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (h.radial_eq hy i).symm)
    EventuallyEq.rfl

lemma curl [CurvatureAPI] (hx : x ∈ S) (hf : r.B (slot A I)) (hd : r.B (D A I)) :
    r.B (d2 (slot A I)) := by
  have p (a b c) := (hd.get a).mv (h.cF hx b c)
  exact h.slot_curl hx h.diff hf fun a b c =>
    (((p a b c).add (p b c a)).add (p c a b)).eqn
      fun _ hy => (curl_slot (h.reg hy) a b c).symm

lemma div (hx : x ∈ S) (hf : r.B (slot A I)) (hd : r.B (D A I)) :
    r.B (div2 (toMetric A) (slot A I)) :=
  h.slot_div hx h.diff hf fun b =>
    (h.contract hx (fun i j => (hd.get i).mv (h.cF hx j b))).eqn fun y hy => by
      rw [div_slot, h.eqn y hy]; simp

lemma parallel [CurvatureAPI] [EnergyAPI]
    (hb : ∀ y ∈ S, rad (sp y) = y 0 → slot A I y = 0)
    (hx : x ∈ S) : D A I x = 0 := by
  have r0 (z) := Rate.B.refl S z (fun y => (slot A I y, D A I y))
  have hf : RadialBounds S (toMetric A) (slot A I) (D A I) := {
    df := fun y hy => diff_slot (h.reg hy) (h.diff y hy)
    da := fun _ => h.diffDI
    boundary := hb
    af := fun _ _ => .of_forall (slot_skew A I)
    curl := fun z hz => h.curl hz (r0 z).fst (r0 z).snd
    div := fun z hz => h.div hz (r0 z).fst (r0 z).snd
    transport := fun z => h.transport (r0 z).fst (r0 z).snd
  }
  exact h.zero (fun y hy _ hc hp => (EnergyAPI.radial h.base hc hf y (interior_subset hy) hp).2)
    hx (h.diffDI hx).continuousAt

end Radial

/-! ## Assembly -/

public theorem provider [CurvatureAPI] [GeometryAPI] [EnergyAPI] : G.SubsidiaryAPI where
  propagate {A H I S} base cuts ha hh hi red radial hb _ hx := by
    have hs : Setup A S := ⟨base, cuts, ha⟩
    have hr : Reduced A S H :=
      ⟨hs, hh, red, fun y hy he => (hb y hy he).1⟩
    have h : Clean A S := ⟨hs, fun _ hy => (hr.vanish hy).2⟩
    have hp : Radial A S I :=
      ⟨h, fun y hy => (hi y hy).of_le (by decide), radial⟩
    exact ⟨(hr.vanish hx).1, h.eqn _ hx,
      h.normal (fun y hy he => ⟨(hb y hy he).2.1, (hb y hy he).2.2.1⟩) hx,
      hp.parallel (fun y hy he => funext fun a => funext ((hb y hy he).2.2.2 a)) hx⟩

end NP.Subsidiary
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Subsidiary.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
