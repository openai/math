module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Along
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- end internal

/-!
# Naturality under coordinate changes

Pointwise transformation laws under pullback by `F`, requiring as
invertibility hypothesis just a nonvanishing Jacobian determinant
(no global inverse). For connection and Riemann we use submanifold
geometry in codimension zero from `Along`.
Other second- and first-order operators then follow by tensor algebra and
the chain rule.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open scoped PD TensRing

variable {d e : ℕ} {x : X d}

open Filter Topology

theorem gradCov_comp {f : X e → ℝ} {F : X d → X e}
    (hf : DifferentiableAt ℝ f (F x)) (hF : DifferentiableAt ℝ F x) :
    gradCov (f ∘ F) x = pullCovector F (gradCov f) x := /-impl-/
  funext fun i => pd_comp i hf hF

theorem pd_pullMetric {g : X e → Mat e} {F : X d → X e}
    (hg : CAt 1 g (F x)) (hF : CAt 2 F x) (i j k : Fin d) :
    pd i (pullMetric F g) x j k =
      (∑ a, pd i F x a * (pd a g (F x)).bil (pd j F x) (pd k F x)) +
        (g (F x)).bil (pd i (pd j F) x) (pd k F x) +
        (g (F x)).bil (pd j F x) (pd i (pd k F) x) := /-impl-/ by
  rw [← pd_mat_entry i ((pullMetric_reg hF hg).diff le_rfl)]
  have f' := hF.diff (by decide)
  have g' := hg.diff le_rfl
  have p (j : Fin d) := (hF.pd (l := 1) j le_rfl).diff le_rfl
  have e : DifferentiableAt ℝ (fun y => g (F y)) x := g'.comp x f'
  simp only [pullMetric_apply, pd_bil _ e (p j) (p k), pd_comp _ g' f']
  simp only [Mat.bil, Axes.coord_pi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

variable {F : X d → X d}

theorem jac_pullChrist (Γ : Arr3 d) (hne : (jac F x).det ≠ 0) (a i j : Fin d) :
    ∑ k, jac F x a k * pullChrist F x Γ k i j =
      pd i (pd j F) x a + (Γ a).bil (pd i F x) (pd j F x) := /-impl-/
  congrFun (Mat.mv_inv_mv hne _) a

theorem pd_pd_of_pullChrist {Γ Γ' : Arr3 d} (hne : (jac F x).det ≠ 0)
    (he : Γ = pullChrist F x Γ') (i j : Fin d) :
    pd i (pd j F) x = (jac F x).mv (fun a => Γ a i j) -
      fun a => (Γ' a).bil (pd i F x) (pd j F x) := /-impl-/ by
  funext a
  rw [he, Pi.sub_apply, Mat.mv_apply, jac_pullChrist _ hne, add_sub_cancel_right]

@[simp] theorem pullChrist_id (Γ : Arr3 d) :
    pullChrist id x Γ = Γ := /-impl-/ by
  have p (j : Fin d) : pd j (id : X d → X d) = fun _ => axis (X d) j :=
    funext fun _ => pd_id j
  funext k i j
  simp only [pullChrist, jac_id, Mat.inv_one, p, pd_const, Pi.zero_apply,
    zero_add, Mat.bil_axis_axis, Mat.one_apply]
  simp

variable {g T : X d → Mat d} {f : X d → ℝ} {V ω : X d → X d}

/-! ## Connection and first-order operators -/

-- begin internal

private theorem split (g : X d → Mat d) (hne : (jac F x).det ≠ 0) :
    Along.Split F g x 0 := by
  intro a b
  simp only [pullMetric, Mat.inv_pull]
  simp only [Mat.pull_apply, Mat.tp_apply, Pi.zero_apply, ← jac_apply]
  tens_ring [Mat.mm_inv_sum hne]

private theorem pd_pullVector (hV : CAt 1 V (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) (i k : Fin d) :
    pd i (pullVector F V) x k =
      ∑ a, (jac F x).inv k a *
        ((∑ b, jac F x b i * pd b V (F x) a) -
          ∑ j, pd i (pd j F) x a * pullVector F V x j) := by
  -- Differentiate jac F · pullVector F V = V ∘ F, then apply the inverse.
  have hw := pullVector_reg hF hne hV
  have e (a : Fin d) : (fun y => V (F y) a) =ᶠ[𝓝 x]
      (fun y => ∑ j, pd j F y a * pullVector F V y j) := by
    filter_upwards [ev_jac_det (hF.lower (by decide)) hne] with y hy
    exact congrFun (Mat.mv_inv_mv hy (V (F y))).symm a
  generalize pullVector F V = W at *
  have E (a : Fin d) := pd_congr i (e a)
  pdiff at E
  simp only [Axes.coord_pi, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← jac_apply F] at E
  simp_rw [E]
  tens_ring [Mat.inv_mm_sum hne]

-- end internal

theorem christ_pull (hg : MetricAt 1 g (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    christ (pullMetric F g) x = pullChrist F x (christ g (F x)) := /-impl-/ by
  have E := Along.split_D hF hg (hg.pull hF hne).det (split g hne)
  simp only [Pi.zero_apply, zero_mul, add_zero, Along.D, ← jac_apply F] at E
  funext k i j
  unfold pullChrist
  simp_rw [E]
  tens_ring [Mat.inv_mm_sum hne]

theorem lie_pull (hV : CAt 1 V (F x)) (hg : CAt 1 g (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    lie (pullVector F V) (pullMetric F g) x = (lie V g (F x)).pull (jac F x) := /-impl-/ by
  funext i j
  simp only [lie, pd_pullVector hV hF hne, pd_pullMetric hg hF, pullMetric_apply]
  simp only [pullVector, Mat.mv, Mat.bil, Mat.pull_apply, lie, ← jac_apply F]
  have e (a i j : Fin d) : pd i (pd j F) x a = pd j (pd i F) x a :=
    congrFun (pd_comm i j hF) a
  tens_ring [Mat.mm_inv_sum hne, e]

theorem nabla1_pull (hg : MetricAt 1 g (F x)) (hω : CAt 1 ω (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    nabla1 (pullMetric F g) (pullCovector F ω) x = (nabla1 g ω (F x)).pull (jac F x) := /-impl-/ by
  funext i j
  simp only [nabla1, christ_pull hg hF hne]
  unfold nabla1 pullCovector pullChrist Mat.mv Mat.pull Mat.mm Mat.tp Mat.bil
  simp only [jac_apply]
  pdiff
  simp only [Axes.coord_pi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← jac_apply F]
  tens_ring [Mat.mm_inv_sum hne]

theorem nablaV_pull (hg : MetricAt 1 g (F x)) (hV : CAt 1 V (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    nablaV (pullMetric F g) (pullVector F V) x =
      (jac F x).tp.mm ((nablaV g V (F x)).mm (jac F x).inv.tp) := /-impl-/ by
  funext i j
  simp only [nablaV, pd_pullVector hV hF hne, christ_pull hg hF hne]
  simp only [pullVector, nablaV, Mat.mv, pullChrist, Mat.bil, Mat.mm, Mat.tp_apply, ← jac_apply F]
  tens_ring [Mat.mm_inv_sum hne]

theorem nabla2_pull (hg : MetricAt 1 g (F x)) (hT : CAt 1 T (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    nabla2 (pullMetric F g) (pullMetric F T) x = (nabla2 g T (F x)).pull (jac F x) := /-impl-/ by
  funext i j k
  simp only [nabla2, pd_pullMetric hT hF, christ_pull hg hF hne, pullMetric_apply]
  simp only [pullChrist, Arr3.pull, Mat.pull_apply, Mat.bil, nabla2, ← jac_apply F]
  tens_ring [Mat.mm_inv_sum hne]

theorem hess_pull (hg : MetricAt 1 g (F x)) (hf : CAt 2 f (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    hess (pullMetric F g) (f ∘ F) x = (hess g f (F x)).pull (jac F x) := /-impl-/ by
  rw [← nabla1_gradCov _ (hf.comp x hF), ← nabla1_gradCov g hf,
    ← nabla1_pull hg (gradCov_reg hf) hF hne]
  apply nabla1_congr (EventuallyEq.refl _ _)
  filter_upwards [hF.ev (by decide), hF.continuousAt (hf.ev (by decide))] with y hF hf
  exact gradCov_comp (hf.diff (by decide)) (hF.diff (by decide))

theorem box_pull (hg : MetricAt 1 g (F x)) (hf : CAt 2 f (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    box (pullMetric F g) (f ∘ F) x = box g f (F x) := /-impl-/ by
  rw [box, box, hess_pull hg hf hF hne, pullMetric, Mat.trace_pull _ _ hne]

theorem divV_pull (hg : MetricAt 1 g (F x)) (hV : CAt 1 V (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    divV (pullMetric F g) (pullVector F V) x = divV g V (F x) := /-impl-/ by
  unfold divV
  rw [nablaV_pull hg hV hF hne]
  unfold Mat.tr Mat.mm Mat.tp
  tens_ring [Mat.mm_inv_sum hne]

theorem div2_pull (hg : MetricAt 1 g (F x)) (hT : CAt 1 T (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    div2 (pullMetric F g) (pullMetric F T) x = (jac F x).tp.mv (div2 g T (F x)) := /-impl-/ by
  funext i
  unfold div2
  simp only [nabla2_pull hg hT hF hne]
  simp only [pullMetric, Mat.inv_pull]
  unfold Mat.mv Arr3.pull Mat.pull Mat.mm Mat.tp
  tens_ring [Mat.mm_inv_sum hne]

theorem gradVec_pull (g : X d → Mat d) (hf : DifferentiableAt ℝ f (F x))
    (hF : DifferentiableAt ℝ F x) (hne : (jac F x).det ≠ 0) :
    gradVec (pullMetric F g) (f ∘ F) x = pullVector F (gradVec g f) x := /-impl-/ by
  unfold gradVec
  rw [gradCov_comp hf hF]
  exact Mat.inv_pull_mv _ hne _

/-! ## Curvature -/

section
variable (hg : MetricAt 2 g (F x)) (hF : CAt 3 F x) (hne : (jac F x).det ≠ 0)
include hg hF hne

theorem riem_pull :
    riem (pullMetric F g) x = (riem g (F x)).pull (jac F x) := /-impl-/ by
  funext a b i j
  rw [Along.gauss hF hg (hg.pull hF hne).det (split g hne)]
  simp [second]

theorem ric_pull :
    ric (pullMetric F g) x = (ric g (F x)).pull (jac F x) := /-impl-/ by
  funext i j
  simp only [ric_riem (hg.pull hF hne).det, riem_pull hg hF hne]
  simp only [pullMetric, Mat.inv_pull]
  unfold Arr4.pull Arr4.eval Mat.pull Mat.mm Mat.tp Mat.bil Mat.col
  tens_ring [ric_riem hg.det, Mat.mm_inv_sum hne]

theorem scal_pull :
    scal (pullMetric F g) x = scal g (F x) := /-impl-/ by
  unfold scal
  rw [ric_pull hg hF hne, pullMetric, Mat.trace_pull _ _ hne]

theorem ein_pull :
    ein (pullMetric F g) x = (ein g (F x)).pull (jac F x) := /-impl-/ by
  unfold ein
  rw [ric_pull hg hF hne, scal_pull hg hF hne, pullMetric, Mat.sub_pull, Mat.smul_pull]

theorem kretsch_pull :
    kretsch (pullMetric F g) x = kretsch g (F x) := /-impl-/ by
  unfold kretsch
  rw [riem_pull hg hF hne, pullMetric, Mat.pair4_pull _ _ _ hne]

theorem schouten_pull :
    schouten (pullMetric F g) x = (schouten g (F x)).pull (jac F x) := /-impl-/ by
  unfold schouten
  rw [ric_pull hg hF hne, scal_pull hg hF hne, pullMetric, Mat.smul_pull,
    Mat.sub_pull, Mat.smul_pull]

theorem weyl_pull :
    weyl (pullMetric F g) x = (weyl g (F x)).pull (jac F x) := /-impl-/ by
  unfold weyl
  rw [riem_pull hg hF hne, schouten_pull hg hF hne, pullMetric, Arr4.sub_pull, kulkarni_pull]

end

/-! ## Constraints -/

theorem hamilton_pull (hg : MetricAt 2 g (F x)) (T : X d → Mat d)
    (hF : CAt 3 F x) (hne : (jac F x).det ≠ 0) :
    hamilton (pullMetric F g) (pullMetric F T) x = hamilton g T (F x) := /-impl-/ by
  unfold hamilton
  rw [scal_pull hg hF hne, pullMetric, pullMetric, Mat.trace_pull _ _ hne,
    Mat.pair_pull _ _ _ hne]

theorem momentum_pull (hg : MetricAt 1 g (F x)) (hT : CAt 1 T (F x))
    (hF : CAt 2 F x) (hne : (jac F x).det ≠ 0) :
    momentum (pullMetric F g) (pullMetric F T) x = (jac F x).tp.mv (momentum g T (F x)) := /-impl-/ by
  let S := fun y => T y - (g y).trace (T y) • g y
  have hS : CAt 1 S (F x) := hT.sub ((hg.reg.trace hg.det hT).smul hg.reg)
  unfold momentum
  change _ = (jac F x).tp.mv (div2 g S (F x))
  rw [← div2_pull hg hS hF hne]
  apply div2_congr (EventuallyEq.refl _ _)
  filter_upwards [ev_jac_det (hF.lower (by decide)) hne] with y hy
  simp only [S, pullMetric, Mat.trace_pull _ _ hy, Mat.sub_pull, Mat.smul_pull]

theorem constraints_pull {Λ : ℝ} (hg : MetricAt 2 g (F x)) (hT : CAt 1 T (F x))
    (hF : CAt 3 F x) (hne : (jac F x).det ≠ 0) :
    ConstraintsAt Λ (pullMetric F g) (pullMetric F T) x ↔ ConstraintsAt Λ g T (F x) := /-impl-/ by
  have ht : (jac F x).tp.det ≠ 0 := by rwa [Mat.det_tp]
  unfold ConstraintsAt
  rw [hamilton_pull hg T hF hne,
    momentum_pull (hg.lower (by decide)) hT (hF.lower (by decide)) hne]
  simp only [← (Mat.mv_injective ht).eq_iff (a := momentum g T (F x)) (b := 0), Mat.mv_zero]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
