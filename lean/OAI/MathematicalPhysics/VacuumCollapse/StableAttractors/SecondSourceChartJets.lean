module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

/-!
# Convergence under changes of chart

Some `CvJet` rules; in particular for the alignment charts and for
pulling back a metric.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {k : ℕ∞} {d e : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Axes E ι] {z : ℋ E} {z₀ : E} {x : ℋ (X d)} {x₀ : X d}
  {F : ℋ (X d → X e)} {F₀ : X d → X e}

namespace CvJet

theorem jacobian (h : CvJet (k+1) F x F₀ x₀) : CvJet k (jac F) x (jac F₀) x₀ :=
  pi fun i => pi fun j => (h.pd j le_rfl).apply i

theorem pull_mat {g : ℋ (E → Mat e)} {g₀ : E → Mat e} {A : ℋ (E → Mat e d)} {A₀ : E → Mat e d}
    (hg : CvJet k g z g₀ z₀) (hA : CvJet k A z A₀ z₀) :
    CvJet k (fun y => (g y).pull (A y)) z (fun y => (g₀ y).pull (A₀ y)) z₀ :=
  (hg.prodMk hA).smooth (CAt.lower Mat.smooth_pull.contDiffAt le_top)

theorem pull_metric (hf : CvJet (k+1) F x F₀ x₀) {g : ℋ (X e → Mat e)} {g₀ : X e → Mat e}
    (hg : CvJet k g (F x) g₀ (F₀ x₀)) :
    CvJet k (pullMetric F g) x (pullMetric F₀ g₀) x₀ :=
  (hg.comp (hf.lower le_self_add)).pull_mat hf.jacobian

theorem xcons {t : ℋ (E → ℝ)} {t₀ : E → ℝ} {g : ℋ (E → X e)} {g₀ : E → X e}
    (ht : CvJet k t z t₀ z₀) (hg : CvJet k g z g₀ z₀) :
    CvJet k (fun y => X.cons (t y) (g y)) z (fun y => X.cons (t₀ y) (g₀ y)) z₀ :=
  pi (Fin.cases ht hg.apply)

theorem xtail {g : ℋ (E → X (e+1))} {g₀ : E → X (e+1)} (hg : CvJet k g z g₀ z₀) :
    CvJet k (X.tail ∘ g) z (X.tail ∘ g₀) z₀ :=
  pi fun i => hg.apply i.succ

end CvJet

namespace Source

theorem chart_cv {c : Config} {u : ℋ (ℝ → Pose c)} {u₀ : ℝ → Pose c}
    {p : ℋ (X 4)} {p₀ : X 4}
    (hu : CvJet k u (p 0) u₀ (p₀ 0)) (hp : Cv p p₀) (hv : (u₀ (p₀ 0)).Valid) :
    CvJet k (chart u) p (chart u₀) p₀ ∧ CvJet k (unchart u) p (unchart u₀) p₀ := by
  have i := CvJet.id (k := k) hp
  have t := i.apply 0
  have r := (CvJet.comp (f := fun y : X 4 => y 0) (f₀ := fun y => y 0) hu t).prodMk i.xtail
  exact ⟨t.xcons (r.smooth ((hv.smooth_fwd _).lower le_top)),
    t.xcons (r.smooth ((hv.smooth_back _).lower le_top))⟩

end Source

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
