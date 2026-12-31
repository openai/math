module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz -- internal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial -- internal
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Derivatives of matrix operations -/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
open Extensions
set_option autoImplicit false
open scoped Accelerate

section

open _root_.Filter Topology

variable {d e f : ℕ}

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
variable (i : ι) {x : E} {A : E → Mat d e} {g : E → Mat d}

omit [Axes E ι] in
private theorem diff_tp (h : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => (A y).tp) x :=
  (Mat.smooth_tp.differentiable (by simp) _).comp x h

omit [Axes E ι] in
private theorem diff_mm {B : E → Mat e f} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => (A y).mm (B y)) x :=
  (Mat.smooth_mm.differentiable (by simp) _).comp x (ha.prodMk hb)

theorem pd_tp (ha : DifferentiableAt ℝ A x) :
    pd i (fun y => (A y).tp) x = (pd i A x).tp := by
  funext a b
  rw [← pd_mat_entry i (diff_tp ha)]
  exact pd_mat_entry i ha b a

theorem pd_tr (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => (g y).tr) x = (pd i g x).tr := by
  unfold Mat.tr
  rw [pd_sum i (fun a _ => differentiableAt_pi.mp (differentiableAt_pi.mp hg a) a)]
  simp only [pd_mat_entry i hg]

theorem pd_dotProduct {u v : E → X d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pd i (fun y => u y ⬝ᵥ v y) x = pd i u x ⬝ᵥ v x + u x ⬝ᵥ pd i v x := /-impl-/
  pd_bilinear (dotCLM _) i hu hv

theorem pd_mm {B : E → Mat e f} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) :
    pd i (fun y => (A y).mm (B y)) x =
      (pd i A x).mm (B x) + (A x).mm (pd i B x) := by
  funext a b
  rw [← pd_mat_entry i (diff_mm ha hb)]
  have h := pd_dotProduct i (differentiableAt_pi.mp ha a) (differentiableAt_pi.mp (diff_tp hb) b)
  rw [pd_apply i ha, pd_apply i (diff_tp hb), pd_tp i hb] at h
  exact h

omit [Axes E ι] in
private theorem diff_mv {v : E → X e} (ha : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y => (A y).mv (v y)) x :=
  (Mat.smooth_mv.differentiable (by simp) _).comp x (ha.prodMk hv)

theorem pd_mv {v : E → X e} (ha : DifferentiableAt ℝ A x)
    (hv : DifferentiableAt ℝ v x) :
    pd i (fun y => (A y).mv (v y)) x =
      (pd i A x).mv (v x) + (A x).mv (pd i v x) := /-impl-/
  pd_bilinear Mat.clmEquiv.toContinuousLinearMap i ha hv

theorem pd_bil {u : E → X d} {v : E → X e} (ha : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    pd i (fun y => (A y).bil (u y) (v y)) x =
      (pd i A x).bil (u x) (v x) +
      (A x).bil (pd i u x) (v x) + (A x).bil (u x) (pd i v x) := by
  simp only [Mat.bil_eq_dot]
  rw [pd_dotProduct i hu (diff_mv ha hv), pd_mv i ha hv, dotProduct_add, add_left_comm, add_assoc]

theorem pd_pull (hg : DifferentiableAt ℝ g x) (ha : DifferentiableAt ℝ A x) :
    pd i (fun y => (g y).pull (A y)) x =
      (pd i g x).pull (A x) + (pd i A x).tp.mm ((g x).mm (A x)) +
      (A x).tp.mm ((g x).mm (pd i A x)) := by
  unfold Mat.pull
  rw [pd_mm i (diff_tp ha) (diff_mm hg ha), pd_tp i ha, pd_mm i hg ha, Mat.mm_add,
    add_left_comm, add_assoc]

theorem pd_mat_inv (hg : DifferentiableAt ℝ g x) (hne : (g x).det ≠ 0) :
    pd i (fun y => (g y).inv) x = (g x).dInv (pd i g x) := by
  have ev : (fun y => (g y).mm (g y).inv) =ᶠ[𝓝 x] (fun _ => Mat.one d) := by
    filter_upwards [hg.continuousAt.eventually (Mat.isOpen_det.mem_nhds hne)]
      with _ hy using Mat.mm_inv hy
  have hi : DifferentiableAt ℝ (fun y => (g y).inv) x :=
    ((Mat.smoothAt_inv hne).diff le_top).comp x hg
  have h := pd_congr i ev
  rw [pd_mm i hg hi, pd_const] at h
  have h' := congrArg (g x).inv.mm (eq_neg_of_add_eq_zero_right h)
  rw [← Mat.mm_assoc, Mat.inv_mm_self hne, Mat.one_mm, Mat.mm_neg] at h'
  exact h'

namespace Mat

private theorem hasFDerivAt_dens {g : Mat d} (hne : g.det ≠ 0) :
    HasFDerivAt dens ((g.dens / (2 * g.det)) • fderiv ℝ det g) g := by
  have ha := (hasDerivAt_abs hne).sqrt (abs_ne_zero.mpr hne)
  have h : (SignType.sign g.det : ℝ) / (2 * √|g.det|) = g.dens / (2 * g.det) := by
    unfold dens
    have : 0 < √|g.det| := Real.sqrt_pos.2 (abs_pos.mpr hne)
    field_simp
    rw [Real.sq_sqrt (abs_nonneg _), sign_mul_self]
  rw [h] at ha
  exact ha.comp_hasFDerivAt g (smooth_det.differentiable (by simp) g).hasFDerivAt

theorem fderiv_inv {g : Mat d} (hne : g.det ≠ 0) (h : Mat d) :
    fderiv ℝ inv g h = g.dInv h := /-impl-/ by
  have p := hasDerivAt_affine g h 0
  rw [← (((smoothAt_inv hne).diff le_top).along_line h).deriv, ← pd_real,
    pd_mat_inv () p.differentiableAt (by simpa), pd_real, p.deriv, zero_smul, add_zero]

theorem fderiv_det {g : Mat d} (hne : g.det ≠ 0) (h : Mat d) :
    fderiv ℝ det g h = g.det * (g.inv.mm h).tr := /-impl-/ by
  have hi : g.toMatrix * g.inv.toMatrix = 1 := congrArg toMatrix (mm_inv hne)
  obtain ⟨p, hp⟩ := Diff.det_expansion hi h.toMatrix
  let a := (g.inv.mm h).tr
  have he : (fun t : ℝ => det (g + t • h)) =
      (fun t => g.det * (1 + a * t + p.eval t * t^2)) := funext hp
  rw [← ((smooth_det.differentiable (by simp) g).along_line h).deriv, he]
  apply HasDerivAt.deriv
  simpa [a] using
    ((((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1).add
      ((p.hasDerivAt 0).mul ((hasDerivAt_id' (0 : ℝ)).pow 2))).const_mul g.det

theorem fderiv_dens {g : Mat d} (hne : g.det ≠ 0) (h : Mat d) :
    fderiv ℝ dens g h = g.dens * (g.inv.mm h).tr / 2 := by
  rw [(hasFDerivAt_dens hne).fderiv, smul_apply, smul_eq_mul, fderiv_det hne]
  field_simp

end Mat

theorem pd_det (hg : DifferentiableAt ℝ g x) (hne : (g x).det ≠ 0) :
    pd i (fun y => (g y).det) x = (g x).det * ((g x).inv.mm (pd i g x)).tr := by
  rw [pd_chain i (Mat.smooth_det.differentiable (by simp) _) hg, Mat.fderiv_det hne]

theorem pd_dens (hg : DifferentiableAt ℝ g x) (hne : (g x).det ≠ 0) :
    pd i (fun y => (g y).dens) x = (g x).dens * ((g x).inv.mm (pd i g x)).tr / 2 := by
  rw [pd_chain i (Mat.hasFDerivAt_dens hne).differentiableAt hg, Mat.fderiv_dens hne]

end

namespace Extensions.HasDerivAt

open StableAttractors

variable {d e : ℕ} {t : ℝ}
  {A : ℝ → Mat d e} {A' : Mat d e}
  {u : ℝ → X d} {v : ℝ → X e} {u' : X d} {v' : X e}

theorem mv (ha : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (A s).mv (v s)) (A'.mv (v t) + (A t).mv v') t := /-impl-/
  (Mat.clmEquiv.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hv

theorem matBil (ha : HasDerivAt A A' t)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => (A s).bil (u s) (v s))
      (A'.bil (u t) (v t) + (A t).bil u' (v t) + (A t).bil (u t) v') t := /-impl-/ by
  simp only [Mat.bil_eq_dot]
  rw [add_assoc, add_left_comm, ← dotProduct_add]
  exact hu.dotProd (ha.mv hv)

theorem matQuad {A : Mat d} {p : ℝ → X d} {v : X d}
    (h : A.Symm) (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => A.bil (p s) (p s)) (2 * A.bil v (p t)) t := by
  simpa only [Mat.zero_bil, zero_add, h.bil (p t) v, two_mul] using
    (hasDerivAt_const t A).matBil hp hp

end Extensions.HasDerivAt

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
