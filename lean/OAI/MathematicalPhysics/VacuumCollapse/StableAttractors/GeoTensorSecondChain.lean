module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Second-order chain rule in components

For compositions, give the explicit formula and also what you get
when contracting against a matrix (e.g., the principal part of
a wave operator under coordinate change). No symmetry needed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {d e : ℕ}

open scoped Accelerate

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable (i : ι) {x : E} {A : E → Mat d e}

theorem pd_mat_entry (h : DifferentiableAt ℝ A x) (a b) :
    pd i (fun y => A y a b) x = pd i A x a b := /-impl-/ by
  rw [pd_apply i (differentiableAt_pi.mp h a), pd_apply i h]

end

theorem pd_jac_apply {F : X d → X e} {x : X d} (h : CAt 2 F x) (i a b) :
    pd i (jac F) x a b = pds [i, b] F x a := /-impl-/
  (pd_mat_entry i ((jac_reg (k := 1) h).diff le_rfl) a b).symm.trans
    (pd_apply i ((h.pd b (l := 1) le_rfl).diff le_rfl) a)

variable {x : X d} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {G : X e → Y} {F : X d → X e}

/-- Second-order chain rule. -/
theorem pd_pd_comp (hG : CAt 2 G (F x)) (hF : CAt 2 F x) (i j : Fin d) :
    pd i (pd j (G ∘ F)) x =
      (∑ a, pd i (pd j F) x a • pd a G (F x)) +
        ∑ a, ∑ b, (pd i F x a * pd j F x b) • pd a (pd b G) (F x) := /-impl-/ by
  have E : pd j (G ∘ F) =ᶠ[𝓝 x] fun y => ∑ a, pd j F y a • pd a G (F y) := by
    filter_upwards [hF.ev (by decide), hF.continuousAt (hG.ev (by decide))] with y hF hG
    exact pd_comp j (hG.diff (by decide)) (hF.diff (by decide))
  have dF := hF.diff (by decide)
  have f := (hF.pd j (l := 1) le_rfl).diff1
  have fa := differentiableAt_pi.mp f
  have g a := (hG.pd a (l := 1) le_rfl).diff1
  have gf a := (g a).comp x dF
  unfold Function.comp at gf
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [pd_congr i E, pd_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_smul i (fa a) (gf a), pd_apply i f, pd_comp i (g a) dF]
    simp only [Axes.coord_pi, Finset.smul_sum, smul_smul]
    simp_rw [mul_comm (pd j F x a)]
  · exact fun a _ => (fa a).smul (gf a)

namespace Mat

-- begin internal
-- Pair the pullback of a Y-valued covariant 2-tensor against g;
-- transfer both matrix factors to g.

private theorem transfer (g : Mat d) (A : Mat e d) (w : Fin e → Fin e → Y) :
    (∑ i, ∑ j, g i j • ∑ a, ∑ b, (A a i * A b j) • w a b) =
      ∑ a, ∑ b, g.pull A.tp a b • w a b := by
  simp only [pull_apply, tp, Finset.smul_sum, smul_smul, Finset.sum_smul]
  simp_rw [mul_comm (g _ _) (_ * _)]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle

-- end internal

theorem sum_mul_pull (g : Mat d) (A : Mat e d) (w : Mat e) :
    (∑ i, ∑ j, g i j * w.pull A i j) =
      ∑ a, ∑ b, g.pull A.tp a b * w a b := /-impl-/ by
  simp_rw [pull_apply w]
  exact transfer g A w

/-- Contracted second-order chain rule. The term involving second
derivatives of G has principal coefficient transformed as a
contravariant 2-tensor. -/
theorem tr_pd_pd_comp (hG : CAt 2 G (F x)) (hF : CAt 2 F x) (g : Mat d) :
    (∑ i, ∑ j, g i j • pd i (pd j (G ∘ F)) x) =
      (∑ i, ∑ j, g i j • ∑ a, pd i (pd j F) x a • pd a G (F x)) +
      ∑ a, ∑ b, g.pull (jac F x).tp a b • pd a (pd b G) (F x) := /-impl-/ by
  simp only [pd_pd_comp hG hF, smul_add, Finset.sum_add_distrib]
  exact congrArg (_ + ·) (transfer g (jac F x) _)

end Mat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
