module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.PulseJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.ReturnPlane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManConformalBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent

/-!
# Transport of radiating curvature (ADh2 and ADh4.3)

Write "mark" for taking radiation slots of a curvature (A,screen,A,screen,
with A the U-tangent); tf for removing the screen trace. In incident
boosted coordinates, to leading order,

1. K = − (1/2) ∂U shear,
2. mark Weyl = ∂U K,
3. ∂X mark D = 0 (positive depth X; D the divided Weyl).

Here shear denotes the screen tracefree part of G, and K is linear
in the Christoffels (tf projection, A and two screen vectors contracted).
In 1 and 2 we just need a metric; in 3 a solution (we project the
Maxwell-type equations on D derived from Bianchi, as in ADh4).

In each case we express the remainder as a smooth function of coefficients
(the direction, the metric, blowup differential, etc.) and "active fields"
vanishing on model data (derivatives of the metric, curvature etc.).
This function vanishes when active fields are zero, but also vanishes
identically in the active fields if coefficients take their model values.
This is one way of making "leading order" precise, good for differencing off
the background: `Jump.contact` gives the estimates.

* `Law.jet_radiation`, `Law.jet_transport`: differentiated estimates.
* `Law.signal_of_news`: at macroscopic positive depth, recover the
  incident curvature signal from shear-news convergence.
* `Law.transport_signal`: carry the signal down to arbitrarily small
  positive depths under the tracking hypothesis. Use 3 above and
  integrate the estimate along segments at fixed U and angle. We do
  this on jets; not enough to transport the value since we will need
  derivative convergence at the endpoint as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt TensorLinear
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Coord _root_.Matrix

variable {n : ℕ∞ω}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

@[expose] public section

def shear (θ : V 3) : Mat 4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := scrTF θ
      map_add' := fun _ _ => by simp only [scrTF_tf, add_pull, tf_add]
      map_smul' := fun _ _ => by simp only [scrTF_tf, smul_pull, tf_smul]; rfl }

lemma shear_apply (θ : V 3) (g : Mat 4 4) : shear θ g = scrTF θ g := rfl

lemma cd_shear {θ : E → V 3} {g : E → Mat 4 4} (hθ : ContDiffAt ℝ n θ x)
    (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => shear (θ y) (g y)) x := by
  simp only [shear_apply, scrTF_tf]
  have hs := cd_scr hθ
  refine cd_tf hθ ?_
  unfold pull
  smooth_at

namespace Plan
variable (L : Plan)

/-- Radiation projection. -/
def marked (θ : V 3) (W : T4 4) : Mat 3 3 := of fun i j =>
  eval4 W (L.first.vU θ) ((scr θ).col i) (L.first.vU θ) ((scr θ).col j)

def mark (θ : V 3) : T4 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := L.marked θ
      map_add' := fun _ _ => by ext; exact eval4_add ..
      map_smul' := fun c W => show _ = c • _ by tensor_linear unfolding [marked, eval4] }

lemma mark_apply (θ : V 3) (W : T4 4) : L.mark θ W = L.marked θ W := rfl

lemma cd_mark {θ : E → V 3} {W : E → T4 4} (hθ : ContDiffAt ℝ n θ x)
    (hW : ContDiffAt ℝ n W x) :
    ContDiffAt ℝ n (fun y => L.mark (θ y) (W y)) x := by
  have hs := cd_scr hθ
  have ha := L.first.cd_vU.comp_contDiffAt x hθ
  simp only [mark_apply, marked, eval4, col_apply]
  smooth_at

end Plan

/-- Derivative in depth direction. -/
def along (f : V 4 → E) (t : V 4) :=
  fderiv ℝ f t (tx 0 (angle t))

lemma cd_along {t : V 4} {f : V 4 → E}
    (hf : ContDiffAt ℝ (n+1) f t) (ht : 0 < radius t) :
    ContDiffAt ℝ n (along f) t :=
  (hf.fderiv_right le_rfl).clm_apply (contDiffAt_const.tx (cd_angle ht))

lemma Sound.einsteinScale [CurvatureAPI] {G : Rep} {Ω : V 4 → ℝ} {κ : ℝ} {q : V 4}
    (h : Sound Ω κ 3 G q) (ho : ContDiffAt ℝ 3 Ω q) (hp : 0 < Ω q) :
    EinsteinScaleAt G Ω (scaleSlot G Ω (-3 * κ)) q := by
  have he := ho.continuousAt.eventually (lt_mem_nhds hp)
  refine h.metric.einsteinScaleAt ((h.physical_metric ho hp).of_le (by decide)) ho hp.ne' ?_ ?_
  · filter_upwards [he] with y hy
    rw [physical, inv_pow, smul_inv_smul₀ (pow_ne_zero 2 hy.ne')]
  · filter_upwards [he, h.ricci] with y hy he using he hy

end

namespace Law
open scoped TangentTactic
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projection differentiation in radial direction freezes the angle. -/
lemma freeze (Pj : V 3 → E →L[ℝ] F)
    (hPj : ContDiff ℝ 1 (fun y : V 3 × E => Pj y.1 y.2))
    {f : V 4 → E} {t v : V 4}
    (hf : DifferentiableAt ℝ f t)
    (ha : HasTan t v angle 0) :
    fderiv ℝ (fun y => Pj (angle y) (f y)) t v =
      Pj (angle t) (fderiv ℝ f t v) := by
  have hi := hPj.differentiable one_ne_zero (angle t, f t)

  have hf' := HasTan.of_diff (v := v) hf
  have h1 := ((ha.prod hf').comp (.of_diff hi)).eq
  have h2 := (((HasTan.const t v (angle t)).prod hf').comp (.of_diff hi)).eq
  exact h1.trans (h2.symm.trans (hf'.clm (Pj (angle t))).eq)

variable {L : Plan} {t : V 4}

lemma angle_U (ht : 0 < radius t) : HasTan t (Pi.single 0 1) angle 0 := by
  refine ⟨(cd_angle ht).differentiableAt one_ne_zero, ?_⟩
  rw [fderiv_angle ht, screen, ← tx_single_zero, sp_tx, dotProduct_zero,
    zero_smul, sub_self, smul_zero]

lemma angle_X (ht : 0 < radius t) : HasTan t (tx 0 (angle t)) angle 0 := by
  refine ⟨(cd_angle ht).differentiableAt one_ne_zero, ?_⟩
  rw [fderiv_angle ht, screen, sp_tx, rad_eq_one.mp (rad_angle ht),
    one_smul, sub_self, smul_zero]

/-! ## Coefficients -/

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := V 4 →L[ℝ] E

abbrev Coeff := (V 3 × Op (V 4)) × Mat 4 4 × Mat 4 4 × T3 4

def Coeff.dir (c : Coeff) := c.1.1
def Coeff.J (c : Coeff) := c.1.2
def Coeff.g (c : Coeff) := c.2.1
def Coeff.inv (c : Coeff) := c.2.2.1
def Coeff.Γ (c : Coeff) := c.2.2.2

def base (L : Plan) (t : V 4) : Coeff :=
  ((angle t, L.first.pushCLM 0 t), eta 4, eta 4, 0)

def Coeff.diff (c : Coeff) (df : Op E) (i : Fin 4) :=
  df (c.J (Pi.single i 1))

lemma eq_sum (c : Coeff) (df : Op E) (v : V 4) :
    ∑ i, v i • c.diff df i = df (c.J v) := by
  simp only [Coeff.diff, ← map_smul, ← map_sum]

  simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]

lemma base_scr (ht : 0 < radius t) (j : Fin 3) :
    (base L t).J ((scr (angle t)).col j) = 0 := by
  rw [Coeff.J, base, Rig.pushCLM_apply, scr_col,
    Rig.push_tx_screen (proj_perp (rad_angle ht) _), zero_smul]

lemma sum_scr (ht : 0 < radius t) (df : Op E) (j : Fin 3) :
    ∑ i, ((scr (angle t)).col j) i • (base L t).diff df i = 0 := by
  rw [eq_sum, base_scr ht, map_zero]

lemma sum_U (hC : L.first.C ≠ 0) (ht : 0 < radius t) (df : Op E) :
    ∑ i, L.first.vU (angle t) i • (base L t).diff df i = df (Pi.single 0 1) := by
  rw [eq_sum, Coeff.J, base, Rig.pushCLM_apply, Rig.push_vU hC ht, tx_single_zero]

lemma sum_X (hC : L.first.C ≠ 0) (ht : 0 < radius t) (df : Op E) :
    ∑ i, L.first.vD (angle t) i • (base L t).diff df i = df (tx 0 (angle t)) := by
  rw [eq_sum, Coeff.J, base, Rig.pushCLM_apply, Rig.push_vD hC ht]

section
variable [Request] [Design] [Moment]

def tagD (L : Plan) (f : V 4 → E) := fderiv ℝ (L.inc.atTag f)

def coeff (L : Plan) (G : Rep) (t : V 4) : Coeff :=
  let q := L.inc.cast t
  ((angle t, L.first.pushCLM L.inc.α t), G q, (G q)⁻¹, christ G q)

lemma tag_diff (hs : L.inc.Site t) {f : V 4 → E}
    (hf : DifferentiableAt ℝ f (L.inc.cast t)) : DifferentiableAt ℝ (L.inc.atTag f) t :=
  hf.comp t (hs.cd_cast.differentiableAt one_ne_zero)

lemma coeff_deriv (G : Rep) (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    {f : V 4 → E} (hf : DifferentiableAt ℝ f (L.inc.cast t)) (v : V 4) :
    tagD L f t ((coeff L G t).J v) = fderiv ℝ f (L.inc.cast t) v :=
  (hs.source.fderiv_of_cast ha (tag_diff hs hf) v).symm

lemma coeff_diff (G : Rep) (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    {f : V 4 → E} (hf : DifferentiableAt ℝ f (L.inc.cast t)) :
    (coeff L G t).diff (tagD L f t) = fun i => pd i f (L.inc.cast t) :=
  funext (fun _ => coeff_deriv G hs ha hf _)

end

/-! ## First law -/

def act (Γ : T3 4) (v w : V 4) : V 4 := fun i =>
  ∑ j, ∑ k, Γ i j k * v j * w k

lemma act_zero (v w : V 4) : act 0 v w = 0 := by tensor_linear unfolding [act]

lemma tf_zero (θ : V 3) : tf θ 0 = 0 := map_zero (tfLin θ)

def raw (L : Plan) (θ : V 3) (Γ : T3 4) : Mat 3 3 := of fun i j =>
  bil (eta 4) (L.first.vU θ) (act Γ ((scr θ).col j) ((scr θ).col i))

/-- Auxiliary projection of Γ (with *flat* metric). -/
def K (L : Plan) (θ : V 3) : T3 4 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Γ => tf θ (raw L θ Γ)
      map_add' := fun _ _ => by
        rw [← tf_add]; apply congrArg
        tensor_linear unfolding [raw, bil, act]
      map_smul' := fun c _ => by
        rw [RingHom.id_apply, ← tf_smul]; apply congrArg
        tensor_linear unfolding [raw, bil, act] }

lemma cd_K {θ : E → V 3} {Γ : E → T3 4} (hθ : ContDiffAt ℝ n θ x)
    (hΓ : ContDiffAt ℝ n Γ x) : ContDiffAt ℝ n (fun y => K L (θ y) (Γ y)) x := by
  have hs := cd_scr hθ
  have ha := L.first.cd_vU.comp_contDiffAt x hθ
  change ContDiffAt _ _ (fun y => tf _ (raw L (θ y) (Γ y))) _
  refine cd_tf hθ ?_
  unfold raw bil act
  simp only [col_apply]
  smooth_at

abbrev Active₁ := T3 4 × Op (Mat 4 4)

def firstErr (L : Plan) (y : Coeff × Active₁) : Mat 3 3 :=
  let θ := y.1.dir
  let e := (scr θ).col
  let A := L.first.vU θ
  let d i := y.2.2 (y.1.J (e i))
  tf θ (of fun i j =>
    bil (eta 4 - y.1.g) A (act y.2.1 (e j) (e i)) +
    (bil (d i) A (e j) + bil (d j) A (e i)) / 2)

lemma cd_firstErr {y : Coeff × Active₁} : ContDiffAt ℝ n (firstErr L) y := by
  have hθ : ContDiffAt ℝ n (fun z => z.1.1.1) y := contDiffAt_fst.fst.fst
  have hs := cd_scr hθ
  have ha := L.first.cd_vU.comp_contDiffAt y hθ
  unfold firstErr Coeff.dir Coeff.J Coeff.g
  refine cd_tf hθ ?_
  unfold bil act col
  smooth_at

lemma first_silent (c : Coeff) : firstErr L (c, 0) = 0 := by
  refine Eq.trans (congrArg (tf c.dir) ?_) (tf_zero _)
  ext i j
  simp only [of_apply, Prod.fst_zero, Prod.snd_zero, act_zero, bil_zero_right,
    _root_.zero_apply, zero_bil, add_zero, zero_div, Matrix.zero_apply]

lemma first_base (ht : 0 < radius t) (a : Active₁) : firstErr L (base L t, a) = 0 := by
  simp only [firstErr, show (base L t).dir = angle t by rfl, base_scr ht, map_zero,
    show (base L t).g = eta 4 by rfl, sub_self, zero_bil, add_zero, zero_div]
  exact tf_zero _

section
variable [Request] [Design] [Moment]

def act₁ (L : Plan) (G : Rep) (t : V 4) : Active₁ :=
  (christ G (L.inc.cast t), tagD L G t)

def Ktag (L : Plan) (G : Rep) (t : V 4) :=
  K L (angle t) (christ G (L.inc.cast t))

@[expose] public def Shear (L : Plan) (G : Rep) (t : V 4) :=
  shear (angle t) (G (L.inc.cast t))

lemma first_law [CurvatureAPI] {G : Rep}
    (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    (hg : IsMetricAt 1 G (L.inc.cast t)) :
    Ktag L G t + (2⁻¹ : ℝ) • pd 0 (Shear L G) t = firstErr L (coeff L G t, act₁ L G t) := by
  let q := L.inc.cast t
  let A := L.first.vU (angle t)
  have ht := hs.source.pos
  have hd := hg.contDiffAt.differentiableAt one_ne_zero
  have hu : (coeff L G t).J A = Pi.single 0 1 :=
    (Rig.push_vU hs.source.C ht).trans (tx_single_zero _)
  have hd' : pd 0 (Shear L G) t = shear (angle t) (fderiv ℝ G q A) := by
    rw [← coeff_deriv G hs ha hd A, hu]
    exact freeze shear (contDiff_iff_contDiffAt.mpr (fun _ => cd_shear contDiffAt_fst contDiffAt_snd))
      (tag_diff hs hd) (angle_U ht)

  change tf (angle t) (raw L _ _) + _ = _
  rw [hd', shear_apply, scrTF_tf, ← tf_smul, ← tf_add]
  apply congrArg (tf (angle t))
  ext i j
  let e := (scr (angle t)).col
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pull_apply]
  change bil (eta 4) A (christApply G q (e j) (e i)) + _ =
    bil (eta 4 - G q) A (christApply G q (e j) (e i)) +
    (bil (tagD L G t ((coeff L G t).J (e i))) A (e j) +
      bil (tagD L G t ((coeff L G t).J (e j))) A (e i)) / 2
  rw [coeff_deriv G hs ha hd, coeff_deriv G hs ha hd, sub_bil, hg.christApply_symm,
    hg.bil_christApply]
  ring

end

/-! ## Second law -/

/-- Riemann from coefficients and Christoffel data.
In the Γ² term one factor is treated as a coefficient. -/
def curv (c : Coeff) (Γ : T3 4) (d : Op (T3 4)) : T4 4 :=
  KC.lower c.g fun i j k l =>
    c.diff d k i l j - c.diff d l i k j +
    ∑ a, (c.Γ i k a * Γ a l j - c.Γ i l a * Γ a k j)

/-- Screen trace via inverse metric defect. -/
def defect (K : Mat 4 4) (A : V 4) (W : T4 4) :=
  ∑ i, ∑ j, ∑ k, ∑ l, K l j * W i j k l * A i * A k

lemma trace_marked [CurvatureAPI] {G : Rep} {q : V 4}
    (hg : IsMetricAt 2 G q)
    (hC : L.first.C ≠ 0) {θ : V 3} (hθ : rad θ = 1) :
    trace (L.mark θ (weyl G q)) =
      defect (eta 4 - (G q)⁻¹) (L.first.vU θ) (weyl G q) := by
  rw [Plan.mark_apply, L.eta_split hC hθ]
  change ∑ i, L.marked _ _ i i = _
  tensor_linear unfolding [Plan.marked, eval4, defect]
    [hg.trace_weyl, hg.weyl_skew_left, hg.weyl_skew_right]

lemma tf_kul {θ : V 3} (hθ : rad θ = 1) (S : Mat 4 4) :
    tf θ (L.mark θ (kulkarni (eta 4) S)) = 0 := by
  have he : L.mark θ (kulkarni (eta 4) S) =
      bil S (L.first.vU θ) (L.first.vU θ) • scrProj θ := by
    ext i j

    rw [Plan.mark_apply, Plan.marked, of_apply, eval4_kulkarni, L.vU_null hθ, L.vU_scr hθ,
      bil_comm (isSymm_eta _) _ (L.first.vU _), L.vU_scr hθ, ← pull_apply (eta 4), eta_pull_scr hθ,
      zero_mul, zero_mul, mul_zero, sub_zero, sub_zero, zero_add]
    rfl
  rw [he, tf_smul, tf_proj hθ, smul_zero]

lemma curv_base (hC : L.first.C ≠ 0) (ht : 0 < radius t)
    (Γ : T3 4) (d : Op (T3 4)) :
    L.mark (angle t) (curv (base L t) Γ d) =
      raw L (angle t) (d (Pi.single 0 1)) := by
  rw [Plan.mark_apply, curv, show (base L t).g = eta 4 by rfl,
    show (base L t).Γ = 0 by rfl]
  tensor_linear unfolding [Plan.marked, eval4, KC.lower, raw, bil, act]
    [sum_scr (L := L) ht d, sum_U hC ht d]

abbrev Active₂ := (T3 4 × Op (T3 4)) × Mat 4 4 × T4 4

def secondErr (L : Plan) (y : Coeff × Active₂) : Mat 3 3 :=
  let θ := y.1.dir
  let R := curv y.1 y.2.1.1 y.2.1.2
  tf θ (L.mark θ (R - kulkarni y.1.g y.2.2.1)) +
    (defect (eta 4 - y.1.inv) (L.first.vU θ) y.2.2.2 / 2) • scrProj θ -
    K L θ (y.2.1.2 (Pi.single 0 1))

lemma cd_curv {y : Coeff × Active₂} :
    ContDiffAt ℝ n (fun z => curv z.1 z.2.1.1 z.2.1.2) y := by
  unfold curv KC.lower Coeff.g Coeff.diff Coeff.J Coeff.Γ
  smooth_at

lemma cd_secondErr {y : Coeff × Active₂} : ContDiffAt ℝ n (secondErr L) y := by
  have hθ : ContDiffAt ℝ n (fun z => z.1.1.1) y := contDiffAt_fst.fst.fst
  have ha := L.first.cd_vU.comp_contDiffAt y hθ
  unfold secondErr Coeff.dir Coeff.g Coeff.inv
  refine ((cd_tf hθ (L.cd_mark hθ (cd_curv.sub ?_))).add
    ((ContDiffAt.div_const ?_ (2 : ℝ)).smul (cd_proj hθ))).sub (cd_K hθ ?_)
  · unfold kulkarni
    smooth_at
  · unfold defect
    smooth_at
  · smooth_at

lemma second_base (hC : L.first.C ≠ 0) (ht : 0 < radius t) (a : Active₂) :
    secondErr L (base L t, a) = 0 := by
  have hd (A W) : defect 0 A W = 0 := by tensor_linear unfolding [defect]
  have ht' (R S) : tf (angle t) (R - S) = tf (angle t) R - tf (angle t) S :=
    map_sub (tfLin _) _ _
  simp only [secondErr, show (base L t).dir = angle t by rfl,
    show (base L t).g = eta 4 by rfl, show (base L t).inv = eta 4 by rfl]
  rw [map_sub, ht', tf_kul (rad_angle ht), curv_base hC ht, sub_zero,
    sub_self, hd, zero_div, zero_smul, add_zero]
  exact sub_self _

lemma second_silent (c : Coeff) : secondErr L (c, 0) = 0 := by
  have hd (K A) : defect K A 0 = 0 := by tensor_linear unfolding [defect]
  have hc : curv c 0 0 = 0 := by
    rw [curv, show c.diff (0 : Op (T3 4)) = 0 by rfl]
    tensor_linear unfolding [KC.lower]
  simp only [secondErr, Prod.fst_zero, Prod.snd_zero, hc, kulkarni_zero, sub_self,
    map_zero, tf_zero, hd, zero_div, zero_smul, _root_.zero_apply, add_zero]

section
variable [Request] [Design] [Moment]

def act₂ (L : Plan) (G : Rep) (t : V 4) : Active₂ :=
  let q := L.inc.cast t
  ((christ G q, tagD L (christ G) t), schouten G q, weyl G q)

lemma second_law [CurvatureAPI] {G : Rep}
    (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    (hg : IsMetricAt 2 G (L.inc.cast t)) :
    L.mark (angle t) (weyl G (L.inc.cast t)) - pd 0 (Ktag L G) t =
      secondErr L (coeff L G t, act₂ L G t) := by
  have hd := (hg.christ_contDiffAt (s := 1) (by decide)).differentiableAt one_ne_zero
  have hd' : pd 0 (Ktag L G) t =
      K L (angle t) (tagD L (christ G) t (Pi.single 0 1)) :=
    freeze (K L) (contDiff_iff_contDiffAt.mpr (fun _ => cd_K contDiffAt_fst contDiffAt_snd))
      (tag_diff hs hd) (angle_U hs.source.pos)

  let q := L.inc.cast t
  have hw : curv (coeff L G t) (christ G q) (tagD L (christ G) t) -
      kulkarni (coeff L G t).g (schouten G q) = weyl G q := by
    rw [curv, coeff_diff G hs ha hd]
    rfl
  simp only [secondErr, act₂, hd', show (coeff L G t).dir = angle t by rfl,
    show (coeff L G t).inv = (G q)⁻¹ by rfl]
  rw [hw, tf, trace_marked hg hs.source.C (rad_angle hs.source.pos), sub_add_cancel]

end

/-! ## Third law -/

abbrev T5 := Fin 4 → T4 4

/-- Covariant derivative using tag-space differential. -/
def cov (c : Coeff) (D : T4 4) (d : Op (T4 4)) : T5 :=
  fun m i j k l =>
    c.diff d m i j k l - ∑ a, (c.Γ a m i * D a j k l +
      c.Γ a m j * D i a k l +
      c.Γ a m k * D i j a l +
      c.Γ a m l * D i j k a)

lemma cov_base (D : T4 4) (d : Op (T4 4)) :
    cov (base L t) D d = (base L t).diff d := by
  unfold cov
  rw [show (base L t).Γ = 0 by rfl]
  tensor_linear

lemma cov_zero (c : Coeff) : cov c 0 0 = 0 := by
  unfold cov
  rw [show c.diff (0 : Op (T4 4)) = 0 by rfl]
  tensor_linear

def curl (N : T5) (B : V 4) : T4 4 :=
  fun i j k l => ∑ m, B m * (N m i j k l - N i m j k l + N j m i k l)

def divergence (N : T5) (g : Mat 4 4) : T3 4 :=
  fun j k l => ∑ m, ∑ i, g m i * N m i j k l

def divMark (L : Plan) (θ : V 3) (d : T3 4) : Mat 3 3 := of fun i j =>
  eval3 d ((scr θ).col i) (L.first.vU θ) ((scr θ).col j)

/-- Maxwell combination. Add curl evaluated in direction B (the depth
vector) and divergence; the ∂A terms cancel in the model. -/
def defectD (L : Plan) (θ : V 3) (N : T5) (g : Mat 4 4) :=
  (2⁻¹ : ℝ) •
    (L.mark θ (curl N (L.first.vD θ)) + divMark L θ (divergence N g))

lemma defectD_base (hC : L.first.C ≠ 0) (ht : 0 < radius t) (d : Op (T4 4)) :
    defectD L (angle t) ((base L t).diff d) (eta 4) =
      L.mark (angle t) (d (tx 0 (angle t))) := by
  rw [L.eta_split hC (rad_angle ht), defectD, Plan.mark_apply, Plan.mark_apply]
  tensor_linear unfolding [Plan.marked, eval4, divMark, eval3, curl, divergence]
    [sum_scr (L := L) ht d, sum_X hC ht d]

lemma defectD_zero {N : T5} {g : Mat 4 4} {θ : V 3}
    (hc : curl N (L.first.vD θ) = 0) (hd : divergence N g = 0) :
    defectD L θ N g = 0 := by
  have hz : divMark L θ 0 = 0 := by tensor_linear unfolding [divMark, eval3]
  rw [defectD, hc, hd, map_zero, hz, add_zero, smul_zero]

abbrev Active₃ := T4 4 × Op (T4 4)

def thirdErr (L : Plan) (y : Coeff × Active₃) : Mat 3 3 :=
  L.mark y.1.dir (y.2.2 (tx 0 y.1.dir)) -
    defectD L y.1.dir (cov y.1 y.2.1 y.2.2) y.1.inv

lemma cd_cov {y : Coeff × Active₃} :
    ContDiffAt ℝ n (fun z => cov z.1 z.2.1 z.2.2) y := by
  unfold cov Coeff.diff Coeff.J Coeff.Γ
  smooth_at

lemma cd_defectD {θ : E → V 3} {N : E → T5} {g : E → Mat 4 4}
    (hθ : ContDiffAt ℝ n θ x) (hN : ContDiffAt ℝ n N x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => defectD L (θ y) (N y) (g y)) x := by
  unfold defectD
  refine (contDiffAt_const (c := (2⁻¹ : ℝ))).smul ((L.cd_mark hθ ?_).add ?_)
  · have hb := L.first.cd_vD.comp_contDiffAt x hθ
    unfold curl
    smooth_at
  · have hd : ContDiffAt ℝ n (fun y => divergence (N y) (g y)) x := by
      unfold divergence
      smooth_at
    have hs := cd_scr hθ
    have ha := L.first.cd_vU.comp_contDiffAt x hθ
    unfold divMark eval3 col
    smooth_at

lemma cd_thirdErr {y : Coeff × Active₃} : ContDiffAt ℝ n (thirdErr L) y := by
  have hθ : ContDiffAt ℝ n (fun z => z.1.1.1) y := contDiffAt_fst.fst.fst
  unfold thirdErr Coeff.dir Coeff.inv
  exact (L.cd_mark hθ (contDiffAt_snd.snd.clm_apply (contDiffAt_const.tx hθ))).sub
    (cd_defectD hθ cd_cov contDiffAt_fst.snd.snd.fst)

lemma third_base (hC : L.first.C ≠ 0) (ht : 0 < radius t) (a : Active₃) :
    thirdErr L (base L t, a) = 0 := by
  rw [thirdErr, cov_base, show (base L t).dir = angle t by rfl,
    show (base L t).inv = eta 4 by rfl, defectD_base hC ht, sub_self]

lemma third_silent (c : Coeff) : thirdErr L (c, 0) = 0 := by
  rw [thirdErr, Prod.fst_zero, Prod.snd_zero, cov_zero, defectD_zero,
    _root_.zero_apply, map_zero, sub_self]
  · tensor_linear unfolding [curl]
  · tensor_linear unfolding [divergence]

lemma pd_compnt {q : V 4} {D : V 4 → T4 4} (hd : DifferentiableAt ℝ D q)
    (m i j k l : Fin 4) :
    pd m (fun x => D x i j k l) q = pd m D q i j k l := by
  tangent_deriv
  · rfl
  · exact hd

lemma curl_zero {q : V 4} {D : V 4 → T4 4} {G : Rep}
    (hd : DifferentiableAt ℝ D q)
    (hs : ∀ᶠ x in 𝓝 q, ∀ i j k l, D x i j k l = D x k l i j)
    (hr : ∀ᶠ x in 𝓝 q, ∀ i j k l, D x i j k l = -D x j i k l)
    (hc : ∀ i j a b c,
      nabla4 G D q a i j b c + nabla4 G D q b i j c a + nabla4 G D q c i j a b = 0)
    (B : V 4) : curl (nabla4 G D q) B = 0 := by
  have ns (m i j k l : Fin 4) : nabla4 G D q m i j k l = nabla4 G D q m k l i j := by
    have hp : pd m D q i j k l = pd m D q k l i j := by
      rw [← pd_compnt hd, ← pd_compnt hd]
      exact Filter.EventuallyEq.pd_eq (hs.mono (fun _ hx => hx ..))
    unfold nabla4
    rw [hp]
    tensor_linear [hs.self_of_nhds]
  have nr (m i j k l : Fin 4) : nabla4 G D q m i j k l = -nabla4 G D q m j i k l := by
    have hp : pd m D q i j k l = -pd m D q j i k l := by
      rw [← pd_compnt hd, ← pd_compnt hd, ← pd_fun_neg]
      exact Filter.EventuallyEq.pd_eq (hr.mono (fun _ hx => hx ..))
    unfold nabla4
    rw [hp]
    tensor_linear [hr.self_of_nhds]
  tensor_linear unfolding [curl] [ns, nr, hc]

section
variable [Request] [Design] [Moment]

def act₃ (L : Plan) (G : Rep) (t : V 4) : Active₃ :=
  (L.inc.atTag (L.inc.divided G) t, tagD L (L.inc.divided G) t)

@[expose] public def MarkD (L : Plan) (G : Rep) (t : V 4) :=
  L.mark (angle t) (L.inc.atTag (L.inc.divided G) t)

lemma third_law [CurvatureAPI] [BianchiAPI] {G : Rep}
    (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    (hg : L.inc.Exact 3 G t) (hp : 0 < depth t) :
    along (MarkD L G) t = thirdErr L (coeff L G t, act₃ L G t) := by
  let D := L.inc.divided G
  let q := L.inc.cast t
  have ho : 0 < L.inc.Ω q := hs.omega.symm ▸ hp
  have he := Sound.einsteinScale hg hs.cd_omega ho
  have hd : DifferentiableAt ℝ D q :=
    (((hs.cd_omega.inv ho.ne').smul
      (he.metric.weyl_contDiffAt (s := 1) (by decide)))).differentiableAt one_ne_zero
  have hcov : cov (coeff L G t) (D q) (tagD L D t) = nabla4 G D q := by
    unfold cov
    rw [coeff_diff G hs ha hd]
    rfl
  have hmet := (he.metric.of_le (s := 2) (by decide)).eventually (by decide)
  rw [thirdErr, act₃]
  change _ = _ - defectD L (angle t) (cov (coeff L G t) (D q) (tagD L D t)) (G q)⁻¹
  rw [hcov, defectD_zero, sub_zero]

  · exact freeze (L.mark) (contDiff_iff_contDiffAt.mpr
      (fun _ => L.cd_mark contDiffAt_fst contDiffAt_snd)) (tag_diff hs hd) (angle_X hs.source.pos)
  · refine curl_zero hd ?_ ?_ (he.closed_divided ho.ne' .rfl) _
    · filter_upwards [hmet] with x hx i j k l
      simp only [D, Boost.divided, Pi.smul_apply]
      rw [hx.weyl_swap]
    · filter_upwards [hmet] with x hx i j k l
      simp only [D, Boost.divided, Pi.smul_apply]
      rw [hx.weyl_skew_left, smul_neg]
  · funext i j k
    exact he.div_divided ho.ne' .rfl i j k

end

/-! ## Combine -/

section
variable [Request] [Design] [Moment] {G B : Rep}

@[expose] public def MarkW (L : Plan) (G : Rep) (t : V 4) :=
  L.mark (angle t) (weyl G (L.inc.cast t))

lemma cd_Ktag (hs : L.inc.Site t) (hg : L.inc.Exact 2 G t) :
    ContDiffAt ℝ 1 (Ktag L G) t :=
  cd_K (cd_angle hs.source.pos)
    (((Sound.metric hg).christ_contDiffAt (by decide)).comp t hs.cd_cast)

public lemma cd_Shear (hs : L.inc.Site t) (hg : L.inc.Exact n G t) :
    ContDiffAt ℝ n (Shear L G) t :=
  cd_shear (cd_angle hs.source.pos) ((Sound.metric hg).contDiffAt.comp t hs.cd_cast)

lemma eventually (hs : L.inc.Site t) (hg : L.inc.Exact n G t) :
    ∀ᶠ y in 𝓝 t, L.inc.Exact n G y :=
  hs.cast_iff.mp (Sound.eventually hg)

lemma radiation [CurvatureAPI] (hs : L.inc.Site t) (ha : L.inc.α ≠ 0)
    (hg : L.inc.Exact 2 G t) (hb : L.inc.Exact 2 B t) :
    MarkW L G t - MarkW L B t +
      (2⁻¹ : ℝ) • pd 0 (pd 0 (fun y => Shear L G y - Shear L B y)) t =
    pd 0 (fun y => firstErr L (coeff L G y, act₁ L G y) -
      firstErr L (coeff L B y, act₁ L B y)) t +
    (secondErr L (coeff L G t, act₂ L G t) -
      secondErr L (coeff L B t, act₂ L B t)) := by
  have he : (fun y => firstErr L (coeff L G y, act₁ L G y) -
      firstErr L (coeff L B y, act₁ L B y)) =ᶠ[𝓝 t]
      fun y => (Ktag L G y - Ktag L B y) +
        (2⁻¹ : ℝ) • pd 0 (fun z => Shear L G z - Shear L B z) y := by
    filter_upwards [hs.eventually, eventually hs hg, eventually hs hb] with y hs hg hb
    rw [← first_law hs ha ((Sound.metric hg).of_le (by decide)),
      ← first_law hs ha ((Sound.metric hb).of_le (by decide)),
      pd_fun_sub ((cd_Shear hs hg).differentiableAt (by decide))
        ((cd_Shear hs hb).differentiableAt (by decide)), smul_sub, add_sub_add_comm]
  have hd : ContDiffAt ℝ 1 (pd 0 (fun z => Shear L G z - Shear L B z)) t :=
    ((cd_Shear hs hg).sub (cd_Shear hs hb)).pd 0 (by decide)
  have h1 := (cd_Ktag hs hg).differentiableAt one_ne_zero
  have h2 := (cd_Ktag hs hb).differentiableAt one_ne_zero
  rw [he.pd_eq, pd_fun_add (h1.fun_sub h2) ((hd.differentiableAt one_ne_zero).fun_const_smul (2⁻¹ : ℝ)),
    pd_fun_const_smul, pd_fun_sub h1 h2,
    ← second_law hs ha (Sound.metric hg), ← second_law hs ha (Sound.metric hb)]
  unfold MarkW
  abel

public lemma cd_MarkD (hs : L.inc.Site t) (hg : L.inc.Exact (n+2) G t) (hp : 0 < depth t) :
    ContDiffAt ℝ n (MarkD L G) t :=
  L.cd_mark (cd_angle hs.source.pos)
    (((hs.cd_omega.inv (hs.omega.symm ▸ hp.ne')).smul
      ((Sound.metric hg).weyl_contDiffAt le_rfl)).comp t hs.cd_cast)

end

/-! ## Differencing estimates -/

variable [Request] [Design] [Scene] [Sparse]
variable {k : ℕ} {G B : Hy Rep} {u : Hy (V 4)}

lemma coeff_jump (h : MetricJump L true (k+1) G B u t) (hs : Home L u t) :
    Jump true k (coeff L G) (coeff L B) (base L) u t := by
  have hg := h.of_le (Nat.le_succ k)
  exact ((Jump.std (cd_angle hs.radius_pos) hs.near).prodMk (jump_push hs)).prodMk
    (hg.prodMk (hg.inv_eta.prodMk (h.christ hs le_rfl)))

omit [Sparse] in
lemma tagD_jump {f g : Hy (V 4 → E)} {a : E}
    (h : Jump true (k+1) (L.inc.atTag f) (L.inc.atTag g) (fun _ => a) u t) :
    Jump true k (tagD L f) (tagD L g) (fun _ => 0) u t :=
  (h.fderiv le_rfl).remodel (Eventually.of_forall (fun _ => fderiv_const_apply ..))

lemma err_jet [FiniteDimensional ℝ E]
    (h : MetricJump L true (k+1) G B u t) (hs : Home L u t)
    {f g : Hy (V 4 → E)}
    (ha : Jump true k f g (fun _ => 0) u t)
    {err : Coeff × E → Mat 3 3}
    (he : ∀ {z}, ContDiffAt ℝ (k+2) err z)
    (hsilent : ∀ c, err (c, 0) = 0)
    (hbase : ∀ {y}, 0 < radius y → ∀ a, err (base L y, a) = 0) :
    JetAt P k (r0 * eps) (fun y => err (coeff L G y, f y) - err (coeff L B y, g y)) u :=
  ((coeff_jump h hs).prodMk ha).contact he
    ((near_radius hs.radius_pos).mono (fun _ hy =>
      contact_of_slices (he.differentiableAt (by simp)) hsilent (hbase hy)))

lemma err_first (h : MetricJump L true (k+1) G B u t) (hs : Home L u t) :
    JetAt P k (r0 * eps)
      (fun y => firstErr L (coeff L G y, act₁ L G y) - firstErr L (coeff L B y, act₁ L B y)) u :=
  err_jet h hs ((h.christ hs le_rfl).prodMk (tagD_jump h))
    cd_firstErr first_silent first_base

lemma err_second (h : MetricJump L true (k+2) G B u t) (hs : Home L u t) :
    JetAt P k (r0 * eps)
      (fun y => secondErr L (coeff L G y, act₂ L G y) - secondErr L (coeff L B y, act₂ L B y)) u := by
  have hc := h.christ hs (j := k+1) le_rfl
  have hr := h.curvature hs (j := k) le_rfl
  exact err_jet (h.of_le (Nat.le_succ (k+1))) hs
    (((hc.of_le (Nat.le_succ k)).prodMk (tagD_jump hc)).prodMk (hr.1.prodMk hr.2))
    cd_secondErr second_silent (second_base hs.C)

/-- Radiation slots of Weyl difference = leading shear contribution + O(r₀ ε). -/
public lemma jet_radiation [CurvatureAPI]
    (h : MetricJump L true (k+2) G B u t) (hs : Home L u t)
    (hg : Ev (L.inc.Exact 2 G u)) (hb : Ev (L.inc.Exact 2 B u)) :
    JetAt P k (r0 * eps) (fun y => MarkW L G y - MarkW L B y +
      (2⁻¹ : ℝ) • pd 0 (pd 0 (fun z => Shear L G z - Shear L B z)) y) u := by
  refine (((err_first (k := k+1) h hs).pd 0).add (err_second h hs)).congr ?_
  filter_upwards [hs.site, hs.pos, hg, hb] with i hs ha hg hb
  filter_upwards [hs.eventually, eventually hs hg, eventually hs hb] with y hs hg hb
  exact radiation hs ha.ne' hg hb

/-- Depth variation of marked divided difference is O(r₀ ε). -/
public lemma jet_transport [CurvatureAPI] [BianchiAPI]
    (h : MetricJump L true (k+1) G B u t) (hs : Home L u t)
    (hd : Jump true (k+1) (L.inc.atTag (L.inc.divided G))
      (L.inc.atTag (L.inc.divided B)) (fun _ => 0) u t)
    (hg : Ev (L.inc.Exact 3 G u)) (hb : Ev (L.inc.Exact 3 B u))
    (hp : Ev (0 < depth u)) :
    JetAt P k (r0 * eps) (along (fun y => MarkD L G y - MarkD L B y)) u := by
  have he := err_jet h hs (f := act₃ L G) (g := act₃ L B)
    ((hd.of_le (Nat.le_succ k)).prodMk (tagD_jump hd))
    cd_thirdErr third_silent (third_base hs.C)
  refine he.congr ?_
  filter_upwards [hs.site, hs.pos, hg, hb, hp] with i hs ha hg hb hp
  filter_upwards [hs.eventually, eventually hs hg, eventually hs hb,
    continuous_depth.continuousAt.eventually (lt_mem_nhds hp)] with y hs hg hb hp
  rw [← third_law hs ha.ne' hg hp, ← third_law hs ha.ne' hb hp, along,
    fderiv_fun_sub ((cd_MarkD (n := 1) hs hg hp).differentiableAt one_ne_zero)
      ((cd_MarkD (n := 1) hs hb hp).differentiableAt one_ne_zero)]
  rfl

end Law

/-! ## Reading a signal -/

namespace Law
open Ultra.Extensions

@[expose] public section

/-- Target screen curvature. -/
def target (L : Plan) (t : V 4) := L.w.R (t 0) (angle t)

/-- Leading shear news in tag space. -/
def news (L : Plan) (t : V 4) :=
  depth t • L.w.news (tx (t 0) (angle t))

variable {L : Plan} {t : V 4} {j k : ℕ}

lemma pd_news (ho : L.Ok j) (hj : j ≠ 0) (ht : 0 < radius t)
    (hu : t 0 < L.w.hi (angle t) + L.w.gap) :
    pd 0 (news L) t = depth t • pd 0 L.w.news (tx (t 0) (angle t)) := by
  let f := news L
  have hf := ho.window.news_cd _ (rad_angle ht) _ hu.le
  have hd : ContDiffAt ℝ j (news L) t :=
    (cd_depth ht).smul (hf.comp t (cd_zero.contDiffAt.tx (cd_angle ht)))
  have hd' : DifferentiableAt ℝ f (tx (t 0) (sp t)) := by
    rw [tx_sp]
    exact hd.differentiableAt (by exact_mod_cast hj)
  have hp := hasDerivAt_pd hd'
  rw [tx_sp] at hp
  refine hp.unique ((hasDerivAt_pd (hf.differentiableAt (by exact_mod_cast hj))).const_smul
    (depth t) |>.congr_of_eventuallyEq (Eventually.of_forall ?_))
  intro u
  simp only [f, news, depth, tx_zero, radius_tx, angle_tx]
  rfl

lemma target_early (ho : L.Ok j) (hj : j ≠ 0) (ht : 0 < radius t)
    (hu : t 0 < L.w.early) :
    target L =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [near_radius ht, (cd_zero (k := 0)).continuous.continuousAt.eventually
    (gt_mem_nhds hu)] with y hy h
  exact ho.window.R_early hj (rad_angle hy) h

section
open Ultra.NearJet.Extensions
variable [Request] [Design] [Scene]

/-- Marked curvature signal. -/
def Signal (L : Plan) (k : ℕ) (B G : Hy Rep) (u : Hy (V 4)) (t : V 4) :=
  NearJet k (fun y => eps⁻¹ • (MarkD L G y - MarkD L B y)) (target L) u t

variable [Sparse] {u : Hy (V 4)} {G B : Hy Rep}

/-- Normalize a remainder estimate. -/
lemma normalized {f : Hy (V 4 → E)} (h : JetAt P k (r0 * eps) f u) (hu : Near (𝓝 t) u) :
    NearJet k (fun y => eps⁻¹ • f y) (fun _ => 0) u t := by
  apply near_of_jet _ tiny_r0 hu
  have he : (eps⁻¹ * (r0 * eps) : Hy ℝ) = (r0 : Hy ℝ) := by
    funext i
    exact (mul_left_comm ..).trans (by rw [inv_mul_cancel₀ eps_pos.ne', mul_one])
  simpa only [he] using h.const_smul (.refl eps⁻¹)

lemma signal_of_news [CurvatureAPI] (ho : L.Ok j) (hj : j ≠ 0)
    (h : MetricJump L true (k+2) G B u t) (hs : Home L u t)
    (hg : Ev (L.inc.Exact 2 G u)) (hb : Ev (L.inc.Exact 2 B u))
    (hx : depth t ≠ 0) (hu : t 0 < L.w.hi (angle t) + L.w.gap)
    (hn : NearJet (k+1)
      (fun y => eps⁻¹ • pd 0 (fun z => Shear L G z - Shear L B z) y) (news L) u t) :
    Signal L k B G u t := by
  have hres := normalized (jet_radiation h hs hg hb) hs.near
  have hd := (cd_depth hs.radius_pos).nearJet (n := k) hs.near
  refine ((hd.inv hx).smul (hres.sub ((NearJet.fixed (c := (2⁻¹ : ℝ)) hs.near).smul
    (hn.pd 0 le_rfl)))).congr ?_ ?_
  · filter_upwards [hs.site] with i hs
    filter_upwards [hs.eventually] with y hs
    rw [pd_fun_const_smul, smul_add, smul_comm (2⁻¹ : ℝ), add_sub_cancel_right,
      MarkD, MarkD, Boost.atTag, Boost.atTag, Boost.divided, Boost.divided,
      hs.omega, map_smul, map_smul, ← smul_sub, smul_comm]
    rfl

  · have chi := (ho.window.cd _ (rad_angle hs.radius_pos)).comp t (cd_angle hs.radius_pos)
    filter_upwards [near_radius hs.radius_pos, continuous_depth.continuousAt.eventually_ne hx,
      (cd_zero (k := 0)).continuous.continuousAt.eventually_lt
        (chi.continuousAt.add continuousAt_const) hu] with y hy hx hu
    rw [pd_news ho hj hy hu, zero_sub, smul_neg, smul_comm, inv_smul_smul₀ hx,
      target, Window.R, neg_div, one_div, neg_smul]

end

lemma div_congr {b : Boost} {G B : Rep} (hs : b.Site t)
    (he : G =ᶠ[𝓝 (b.cast t)] B) :
    b.atTag (b.divided G) =ᶠ[𝓝 t] b.atTag (b.divided B) := by
  filter_upwards [hs.continuous.eventually he.eventuallyEq_nhds] with y hy
  unfold Boost.atTag Boost.divided
  rw [weyl_congr hy]

lemma signal_of_early [Request] [Design] [Scene] (ho : L.Ok j) (hj : j ≠ 0)
    {u : Hy (V 4)} {G B : Hy Rep}
    (hs : Home L u t) (hu : t 0 < L.w.early)
    (he : Ev (G =ᶠ[𝓝 (L.inc.cast u)] B)) :
    Signal L k B G u t := by
  refine (NearJet.fixed hs.near).congr ?_ (target_early ho hj hs.radius_pos hu).symm
  filter_upwards [hs.site, he] with i hs he
  filter_upwards [div_congr hs he] with y hy
  rw [MarkD, MarkD, hy, sub_self, smul_zero]

end

/-! ## Axial segment -/

open MeasureTheory

variable {L : Plan} {t : V 4} {z : ℝ}

def line (z : ℝ) (t : V 4) (s : ℝ) :=
  label (t 0) (depth t + s * (z - depth t)) (angle t)

lemma line_zero (z : ℝ) (t : V 4) : line z t 0 = t := by simp [line]

lemma line_one (z : ℝ) (t : V 4) :
    line z t 1 = label (t 0) z (angle t) := by
  rw [line, one_mul, add_sub_cancel]

lemma cd_line {z s : E → ℝ} {f : E → V 4}
    (hz : ContDiffAt ℝ n z x) (hf : ContDiffAt ℝ n f x) (hs : ContDiffAt ℝ n s x)
    (hp : 0 < radius (f x)) :
    ContDiffAt ℝ n (fun y => line (z y) (f y) (s y)) x := by
  have hd := (cd_depth hp).comp x hf
  exact (cd_zero.contDiffAt.comp x hf).tx
    ((contDiffAt_const.add (hd.add (hs.mul (hz.sub hd)))).smul ((cd_angle hp).comp x hf))

lemma line_hasDeriv (z : ℝ) (t : V 4) (s : ℝ) :
    HasDerivAt (line z t) ((z - depth t) • tx 0 (angle t)) s := by
  have hd := ((hasDerivAt_id' s).mul_const (z - depth t)).const_add (depth t)
  rw [one_mul] at hd
  rw [← tx_smul, mul_zero]
  exact hasDerivAt_label (hasDerivAt_const s (t 0)) hd (angle t)

lemma line_pos (hp : 0 < depth t) (hz : 0 < z) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0 < depth t + s * (z - depth t) :=
  (convex_Ioi (0 : ℝ)).add_smul_sub_mem (x := depth t) (y := z) hp hz hs

def rhs (F : V 4 → E) (z : ℝ) (t : V 4) (s : ℝ) :=
  (z - depth t) • along F (line z t s)

variable {F : V 4 → E}

lemma change_eq [CompleteSpace E] (hp : 0 < depth t) (hz : 0 < z)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (line z t s)) :
    F (label (t 0) z (angle t)) - F t = ∫ s in Icc (0 : ℝ) 1, rhs F z t s := by
  have ht := radius_of_nonneg hp.le
  have hd {s : ℝ} (hs : s ∈ Icc 0 1) := add_pos zero_lt_one (line_pos hp hz hs)
  have hc : ContinuousOn (rhs F z t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    have hf : ContDiffAt ℝ (0+1) F (line z t s) := (h s hs).of_le (by simp)
    have ha := cd_along hf (by rw [line, radius_label (hd hs) (rad_angle ht)]; exact hd hs)
    exact (continuousAt_const.smul (ha.continuousAt.comp (line_hasDeriv z t s).continuousAt)).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F (line z t s)) ?_
      hc.intervalIntegrable, line_one, line_zero]
  rw [uIcc_of_le zero_le_one]
  intro s hs
  have ha : angle (line z t s) = angle t := angle_label (hd hs) (rad_angle ht)
  rw [rhs, along, ha, ← map_smul]
  exact ((h s hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (line_hasDeriv z t s)

lemma change_germ [CompleteSpace E] (hp : 0 < depth t) (hz : 0 < z)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 F (line z t s)) :
    ∀ᶠ y in 𝓝 t, F (label (y 0) z (angle y)) - F y =
      ∫ s in Icc (0 : ℝ) 1, rhs F z y s := by
  have ht : {t} ×ˢ Icc (0 : ℝ) 1 ⊆ interior
      {p : V 4 × ℝ | ContDiffAt ℝ 1 F (line z p.1 p.2)} := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    obtain rfl : y = t := hy
    have hf : ContDiffAt ℝ 1 (fun p : V 4 × ℝ => line z p.1 p.2) (y, s) :=
      cd_line contDiffAt_const contDiffAt_fst contDiffAt_snd (radius_of_nonneg hp.le)
    exact mem_interior_iff_mem_nhds.mpr
      (hf.continuousAt.eventually ((h s hs).eventually (by decide)))
  obtain ⟨U,V,ho,-,hu,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior ht
  filter_upwards [continuous_depth.continuousAt.eventually (lt_mem_nhds hp),
    ho.mem_nhds (hu (mem_singleton t))] with y hp hy
  exact change_eq hp hz (fun s hs => interior_subset (h (show (y,s) ∈ U ×ˢ V from ⟨hy, hv hs⟩)))

variable {u : Hy (V 4)} {w : Hy ℝ} {j k : ℕ}

lemma transport_jet [CompleteSpace E] {b : Budget} {A : Hy ℝ} {f : Hy (V 4 → E)}
    (hu : Near (𝓝 t) u) (ht : 0 < radius t) (hp : Ev (0 < depth u))
    (hw : Near (𝓝 z) w) (hz : Ev (0 < w))
    (h : ∀ s : Hy ℝ, Ev (s ∈ Icc 0 1) →
      Ev (ContDiffAt ℝ 1 f (line w u s)) ∧ JetAt b k A (along f) (line w u s)) :
    JetAt b k A (fun y => f (label (y 0) w (angle y)) - f y) u := by
  have hi (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 1)) :
      JetAt b k A (Function.uncurry (rhs f w)) (u,s) := by
    obtain ⟨s₀,-,hs₀⟩ := isCompact_Icc.exists_near hs
    have hv := NearJet.id (n := k) (hu.prodMk hs₀)
    have hw' := NearJet.const (n := k) hw (hu.prodMk hs₀)
    have hl := ((hw'.prodMk hv).post (cd_line contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd ht))
    have hf := (jet_of_near hl).comp_left (h s hs).2 (.const _)
    simpa only [one_mul] using!
      (jet_of_near (hw'.sub (hv.fst.post (cd_depth ht)))).smul hf (.const _)
  have hj := JetAt.setIntegral_compact (μ := volume) (K := Icc (0 : ℝ) 1)
    (.of_forall (by intro; exact isCompact_Icc)) hi
  simp only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one] at hj

  have hc : Ev (∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (line w u s)) :=
    ev_forall.mpr (fun s => ev_imp.mpr (fun hs => (h s hs).1))
  refine hj.congr ?_
  filter_upwards [hp, hz, hc] with i hp hz hc using change_germ hp hz hc

public lemma jet_label (ht : ExteriorTag u t) (hw : Near (𝓝 z) w) :
    NearJet k (fun y => label (y 0) w (angle y)) (fun y => label (y 0) z (angle y)) u t :=
  ((ht.jet_u.prodMk (.const hw ht.near)).prodMk ht.jet_angle).post
    (contDiffAt_fst.fst.tx ((contDiffAt_const.add contDiffAt_fst.snd).smul contDiffAt_snd))

public lemma incident_label (ht : ExteriorTag u t) (hw : Near (𝓝 z) w)
    (hz : Ev (w ∈ Icc 0 0.506)) :
    IncidentTag (label (u 0) w (angle u)) (label (t 0) z (angle t)) := by
  have he : Ev (depth (label (u 0) w (angle u)) ∈ Icc 0 0.506) := by
    filter_upwards [ht.unit, hz] with i ha hw
    rwa [depth_label (add_pos_of_pos_of_nonneg zero_lt_one hw.1) ha]
  exact ⟨⟨(jet_label (k := 0) ht hw).near, he.mono (fun h => h.1)⟩, he.mono (fun h => h.2)⟩

variable [Request] [Design] [Scene] [Sparse] [CurvatureAPI] [BianchiAPI]
  {G B : Hy Rep} {smooth : Bool} {r : ℕ}

lemma segment_here (ho : L.Ok j) (hb : L.IncRef B)
    (ht : IncidentTag u t) (hp : Ev (0 < depth u))
    (hr : k+3 ≤ r) (h : L.Tracks smooth r B G u) :
    Ev (ContDiffAt ℝ 1 (fun y => MarkD L G y - MarkD L B y) u) ∧
    JetAt P k (r0 * eps) (along (fun y => MarkD L G y - MarkD L B y)) u := by
  have hg : Ev (L.inc.Exact 3 G u) :=
    h.sound.mono (fun he => Sound.of_le he (le_grade smooth (show 3 ≤ r by omega)))
  have he : Ev (L.inc.Exact 3 B u) :=
    (hb.sound _ _ ht).mono (fun he => Sound.of_le he (by decide))
  have hs := ht.home ho
  constructor
  · filter_upwards [hs.site, hg, he, hp] with i hs hg he hp
    exact (cd_MarkD hs hg hp).sub (cd_MarkD hs he hp)
  · have hk : k+1 ≤ r := by omega
    exact jet_transport ((hb.metric.metricJump ht h.metric).of_le hk) hs
      ((h.jump_divided hb ho ht hp).of_le hk) hg he hp

/-- Propagate a signal under tracking on a positive-depth segment. -/
public lemma transport_signal (ho : L.Ok j) (hb : L.IncRef B)
    (ht : ExteriorTag u t) (hp : Ev (0 < depth u))
    (hw : Near (𝓝 z) w) (hz : 0 ≤ z) (hi : Ev (w ∈ Icc (depth u) 0.506))
    (hr : k+3 ≤ r)
    (hseg : ∀ x : Hy ℝ, Ev (x ∈ Icc (depth u) w) →
      L.Tracks smooth r B G (label (u 0) x (angle u)))
    (h : Signal L k B G (label (u 0) w (angle u)) (label (t 0) z (angle t))) :
    Signal L k B G u t := by
  have hz' : Ev (0 < w) := (hp.and hi).mono (fun h => h.1.trans_le h.2.1)
  let f : Hy (V 4 → Mat 3 3) := fun y => MarkD L G y - MarkD L B y
  have he : JetAt P k (r0 * eps) (fun y => f (label (y 0) w (angle y)) - f y) u := by
    apply transport_jet ht.near ht.pos₀ hp hw hz'
    intro s hs
    let x : Hy ℝ := depth u + s * (w - depth u)
    have hx : Ev (x ∈ Icc (depth u) w) := by
      filter_upwards [hi, hs] with i hi hs
      exact (convex_Icc _ _).add_smul_sub_mem (left_mem_Icc.mpr hi.1)
        (right_mem_Icc.mpr hi.1) hs
    have hx' : Ev (x ∈ Icc 0 0.506) := by
      filter_upwards [hp, hi, hx] with i hp hi hx using ⟨hp.le.trans hx.1, hx.2.trans hi.2⟩
    obtain ⟨x₀,-,hn⟩ := isCompact_Icc.exists_near hx'
    refine segment_here ho hb (incident_label ht hn hx') ?_ hr (hseg x hx)
    filter_upwards [hp, hx, ht.unit] with i hp hx ha
    have hx : 0 < x := hp.trans_le hx.1
    rwa [line, depth_label (add_pos zero_lt_one hx) ha]
  refine (((jet_label ht hw).andThen h).sub (normalized he ht.near)).congr ?_ ?_
  · refine .of_forall ?_
    intro
    refine Eventually.of_forall (fun y => ?_)
    dsimp only [f]
    rw [← smul_sub, sub_sub_cancel]
  · filter_upwards [near_radius ht.pos₀] with y hy
    rw [sub_zero, target, label_zero, angle_label
      (add_pos_of_pos_of_nonneg zero_lt_one hz) (rad_angle hy)]
    rfl

end Law

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
