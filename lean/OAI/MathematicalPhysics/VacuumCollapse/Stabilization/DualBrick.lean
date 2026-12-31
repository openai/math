module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import Mathlib.MeasureTheory.Integral.Bochner.Set
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Brick pairing

We use rectangular integrals on a slab with spatial periodicity.
For linear problems with forces, controls or sensors it is convenient
to extend the pairing by linearity to all fields (`brickForm`).

Integration by parts formulas themselves are in terms of the actual
integral (`brickPair`).
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ MeasureTheory SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {a b : ℝ} {u v : Ground (I → ℝ)}

theorem brick_image (a b : ℝ) :
    brick a b = (txCLE 3) '' (Icc a b ×ˢ cube) := by
  ext x
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  rfl

theorem brick_compact (a b : ℝ) : IsCompact (brick a b) := by
  rw [brick_image]
  exact (isCompact_Icc.prod (isCompact_closedBall ..)).image (txCLE 3).continuous

section

variable {X : Type} [MeasurableSpace X] (μ : Measure X)

/-- Scalar integral extended linearly. -/
def integralL : (X → ℝ) →ₗ[ℝ] ℝ :=
  total (fun f => Integrable f μ) (fun f => ∫ x, f x ∂μ)

theorem integralL_eq {f : X → ℝ} (h : Integrable f μ) :
    integralL μ f = ∫ x, f x ∂μ :=
  total_eq (fun _ _ h g => ⟨h.add g, integral_add h g⟩)
    (fun r f h => ⟨h.smul _, integral_smul (μ:=μ) r f⟩) h

theorem integralL_congr {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    integralL μ f = integralL μ g := by
  have hd : f - g =ᵐ[μ] 0 := h.mono fun _ hx => sub_eq_zero.mpr hx
  rw [← sub_eq_zero, ← map_sub, integralL_eq _ ((integrable_zero ..).congr hd.symm),
      integral_congr_ae hd]
  exact integral_zero ..

end

def brickForm (a b : ℝ) :
    Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) →ₗ[ℝ] ℝ :=
  let μ := volume.restrict (brick a b)
  LinearMap.mk₂ ℝ (fun u v => integralL μ fun x => u.uncurry x ⬝ᵥ v.uncurry x)
    (by intros; rw [← map_add]; congr 1; ext; exact add_dotProduct ..)
    (by intros; rw [← map_smul]; congr 1; ext; simp [Ground.uncurry])
    (by intros; rw [← map_add]; congr 1; ext; exact dotProduct_add ..)
    (by intros; rw [← map_smul]; congr 1; ext; simp [Ground.uncurry])

theorem brickForm_apply (a b : ℝ) (u v : Ground (I → ℝ)) :
    brickForm a b u v = integralL (volume.restrict (brick a b))
      fun x => u.uncurry x ⬝ᵥ v.uncurry x := by
  exact rfl

theorem brickForm_comm (a b : ℝ) (u v : Ground (I → ℝ)) :
    brickForm a b u v = brickForm a b v u :=
  congrArg (integralL _) (funext fun _ => dotProduct_comm ..)

theorem brickForm_congr {u' v' : Ground (I → ℝ)}
    (h : ∀ x ∈ brick a b, u.uncurry x ⬝ᵥ v.uncurry x = u'.uncurry x ⬝ᵥ v'.uncurry x) :
    brickForm a b u v = brickForm a b u' v' :=
  integralL_congr _ ((ae_restrict_mem (brick_compact a b).measurableSet).mono h)

theorem brickForm_eq_of_cont
    (h : ContinuousOn (fun x => u.uncurry x ⬝ᵥ v.uncurry x) (brick a b)) :
    brickForm a b u v = brickPair a b u v :=
  integralL_eq _ (h.integrableOn_compact (brick_compact a b))

theorem u_cont {k : ℕ} (hu : u.Class k (Icc a b)) :
    ContinuousOn u.uncurry (brick a b) := by
  intro x hx
  have : ContDiffAt ℝ k u.uncurry x := tx_sp x ▸ hu _ hx.1 _
  exact this.continuousAt.continuousWithinAt

theorem brickForm_eq {j k : ℕ} (hu : u.Class j (Icc a b)) (hv : v.Class k (Icc a b)) :
    brickForm a b u v = brickPair a b u v :=
  brickForm_eq_of_cont <| continuousOn_finsetSum _ fun i _ =>
    (continuousOn_pi.mp (u_cont hu) i).mul (continuousOn_pi.mp (u_cont hv) i)

theorem brickPair_comm (a b : ℝ) (u v : Ground (I → ℝ)) :
    brickPair a b u v = brickPair a b v u := by
  unfold brickPair
  congr 1; ext; exact dotProduct_comm ..

theorem brickPair_congr {u' v' : Ground (I → ℝ)}
    (h : ∀ x ∈ brick a b, u.uncurry x ⬝ᵥ v.uncurry x = u'.uncurry x ⬝ᵥ v'.uncurry x) :
    brickPair a b u v = brickPair a b u' v' :=
  setIntegral_congr_fun (brick_compact a b).measurableSet h

theorem dot_bound {x y : I → ℝ} {A B} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) :
    ‖x ⬝ᵥ y‖ ≤ Fintype.card I * (A * B) := by
  refine (norm_sum_le ..).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => (norm_mul_le ..).trans ?_
  exact mul_le_mul ((norm_le_pi_norm _ _).trans hx) ((norm_le_pi_norm _ _).trans hy)
    (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem brickPair_bound {A B} (hu : ∀ x ∈ brick a b, ‖u.uncurry x‖ ≤ A)
    (hv : ∀ x ∈ brick a b, ‖v.uncurry x‖ ≤ B) :
    ‖brickPair a b u v‖ ≤ Fintype.card I * (A * B) * volume.real (brick a b) :=
  norm_setIntegral_le_of_norm_le_const (brick_compact a b).measure_lt_top fun x hx =>
    dot_bound (hu x hx) (hv x hx)

open SmoothBranching.Ultra in
theorem brickPair_tame {u v : Hy (Ground (I → ℝ))} {B : Budget} {A C : Hy ℝ} {j k : ℕ}
    (hu : u ≲g[B, Iso j (Icc a b)] A) (hv : v ≲g[B, Iso k (Icc a b)] C) :
    brickPair a b u v ≲[B] A * C := by
  obtain ⟨D, eu, hu⟩ := hu
  obtain ⟨E, ev, hv⟩ := hv
  refine Budget.Bound.trans (y := Fintype.card I * (D * E) * volume.real (brick a b))
    (.of_abs_le ?_) ?_
  · filter_upwards [eu, ev] with _ h k
    refine le_trans ?_ (le_abs_self _)
    simpa only [Real.norm_eq_abs] using (brickPair_bound (a := a) (b := b)
      (fun _ hx => Iso_eval h hx.1 _) (fun _ hx => Iso_eval k hx.1 _))
  · ugrow [hu, hv]

theorem integral_brick {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : IntegrableOn f (brick a b)) :
    (∫ x in brick a b, f x) = ∫ t in Icc a b, ∫ x in cube, f (tx t x) :=
  Stab.Laser.integral_txProd hf

theorem brickPair_eq {j k : ℕ} (hu : u.Class j (Icc a b)) (hv : v.Class k (Icc a b)) :
    brickPair a b u v = ∫ t in Icc a b, ∫ x in cube, u t x ⬝ᵥ v t x := by
  have h : ContinuousOn (fun x => u.uncurry x ⬝ᵥ v.uncurry x) (brick a b) :=
    continuousOn_finsetSum _ fun i _ =>
      (continuousOn_pi.mp (u_cont hu) i).mul (continuousOn_pi.mp (u_cont hv) i)
  simp only [brickPair, integral_brick (h.integrableOn_compact (brick_compact a b)), uncurry_tx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
