module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinForm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotate
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
-- Private import with bodies to allow reducing complex products in vring.
import all Mathlib.Basic.Complex.Basic

/-! # Properties of rotation lifts -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped SmoothBranching.VRing

open Filter
open Complex (I)
open scoped Topology ContDiff ComplexConjugate SmoothBranching.FastInstances

open scoped Matrix

/-! ### Rotation as exponential -/

private def spinCrossCL : V 3 →L[ℝ] Q →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := spinCross
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by apply spin_qext; vring
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by apply spin_qext; vring }

lemma contDiff_rotLift (m : ℕ∞ω) : ContDiff ℝ m (Function.uncurry rotLift) := by
  apply ContDiff.comp (g := NormedSpace.exp)
  · exact contDiff_iff_contDiffAt.mpr (fun _ => (NormedSpace.exp_analytic _).contDiffAt)
  · exact contDiff_snd.smul (spinCrossCL.contDiff.comp contDiff_fst)

variable (a : V 3) (s t : ℝ)

private lemma exp_add_smul_aux {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) :
    NormedSpace.exp ((s+t) • x) = NormedSpace.exp (s • x) * NormedSpace.exp (t • x) := by
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl _).smul_left s).smul_right t)
  all_goals rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _

lemma rotLift_add (u : Q) : rotLift a (s + t) u = rotLift a s (rotLift a t u) := by
  exact DFunLike.congr_fun (exp_add_smul_aux s t (spinCross a)) u

lemma rotLift_zero (u : Q) : rotLift a 0 u = u := by
  unfold rotLift
  rw [zero_smul ℝ (spinCross a)]
  simp

lemma rotLift_smul_axis (u : Q) : rotLift (s • a) t u = rotLift a (s * t) u := by
  have h : spinCross (s • a) = s • spinCross a := spinCrossCL.map_smul _ _
  rw [mul_comm s]
  simp only [rotLift, h, mul_smul]

lemma rotLift_zero_axis (u : Q) : rotLift 0 t u = u := by
  simpa [rotLift_zero] using rotLift_smul_axis 0 0 t u

lemma hasDerivAt_rotLiftCL : HasDerivAt (rotLift a) ((spinCross a).comp (rotLift a t)) t :=
  hasDerivAt_exp_smul_const' (spinCross a) t

lemma hasDerivAt_rotLift (u : Q) :
    HasDerivAt (fun t => rotLift a t u) (spinCross a (rotLift a t u)) t := by
  simpa only [map_zero, add_zero] using!
    (hasDerivAt_rotLiftCL a t).clm_apply (hasDerivAt_const t u)

lemma rotLift_comm (u : Q) : rotLift a t (spinCross a u) = spinCross a (rotLift a t u) := by
  exact DFunLike.congr_fun
    ((hasDerivAt_exp_smul_const (spinCross a) t).unique (hasDerivAt_rotLiftCL a t)) u

lemma rotLift_ne_zero {u : Q} (hu : u ≠ 0) : rotLift a t u ≠ 0 := by
  intro h
  apply hu
  rw [← rotLift_zero a u, ← neg_add_cancel t, rotLift_add, h, map_zero]

-- Intertwine infinitesimal rotations through a smooth map and integrate by uniqueness.

private lemma intertwine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Q → E) (dp : Differentiable ℝ p) (u : Q) (L : E →L[ℝ] E)
    (hp : ∀ v, fderiv ℝ p v (spinCross a v) = L (p v))
    (g : ℝ → E) (dg : ∀ s, HasDerivAt g (L (g s)) s) (h : p u = g 0) :
    p (rotLift a t u) = g t := by
  let f s := p (rotLift a s u)
  refine congrFun (show f = g from ODE_solution_unique_univ
    (v := fun _ => L) (s := fun _ => Set.univ) (fun _ => L.lipschitzWith.lipschitzOnWith)
    ?_ (fun s => ⟨dg s,trivial⟩) (t₀ := 0) (by simpa only [f, rotLift_zero] using h)) t
  intro s
  refine ⟨?_,trivial⟩
  unfold f
  rw [← hp]
  exact (dp _).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_rotLift a s u)

lemma fderiv_qsq_spinCross (v : Q) : fderiv ℝ qsq v (spinCross a v) = 0 := by
  rw [fderiv_qsq]
  vring

lemma qsq_rotLift (u : Q) : qsq (rotLift a t u) = qsq u :=
  intertwine a t qsq (contDiff_qsq.differentiable one_ne_zero) u 0
    (fderiv_qsq_spinCross a) (fun _ => qsq u) (fun _ => hasDerivAt_const _ _) rfl

lemma horiz_rotLift (u : Q) : horiz (rotLift a t u) = rotLift a t (horiz u) := by
  refine intertwine a t horiz (contDiff_horiz.differentiable one_ne_zero) u (spinCross a) ?_
    (fun t => rotLift a t (horiz u)) (fun t => hasDerivAt_rotLift a t _)
    (rotLift_zero a _).symm
  intro v
  rw [fderiv_horiz]
  apply spin_qext
  vring

lemma rotLift_smul (c : ℂ) (u : Q) : rotLift a t (c • u) = c • rotLift a t u := by
  let S : Q →L[ℝ] Q := c • .id _ _
  symm
  refine intertwine a t S S.differentiable u (spinCross a) ?_
    (fun t => rotLift a t (c • u)) (fun t => hasDerivAt_rotLift a t _)
    (rotLift_zero a _).symm
  intro v
  rw [S.fderiv]
  apply spin_qext
  vring

lemma fderiv_hopfN_spinCross (u : Q) :
    fderiv ℝ hopfN u (spinCross a u) = Kerr.crossCL a (hopfN u) := by
  refine spin_fderiv_poly (contDiff_hopfN.differentiable one_ne_zero u) _ _
    (hopfN (spinCross a u)) (.of_forall fun t => ?_)
  rw [Kerr.crossCL_apply]
  vring

lemma n_rotLift (u : Q) : n (rotLift a t u) = Kerr.rot a t (n u) := by
  have h := intertwine a t hopfN (contDiff_hopfN.differentiable one_ne_zero) u (Kerr.crossCL a)
    (fderiv_hopfN_spinCross a)
    (fun t => Kerr.rot a t (hopfN u)) (fun t => Kerr.hasDerivAt_rot a t _) (Kerr.rot_zero a _).symm
  rw [n_eq, qsq_rotLift, h, n_eq, map_smul]

variable {u : Q}

lemma fderiv_n_rotLift (hu : u ≠ 0) (v : Q) :
    fderiv ℝ n (rotLift a t u) (rotLift a t v) =
    Kerr.rot a t (fderiv ℝ n u v) := by
  have h₁ := ((differentiableAt_n (rotLift_ne_zero a t hu)).hasFDerivAt.comp u
    (rotLift a t).hasFDerivAt).fderiv
  have h : n ∘ rotLift a t = Kerr.rot a t ∘ n := funext (n_rotLift a t)
  rw [h, ((Kerr.rot a t).hasFDerivAt.comp u (differentiableAt_n hu).hasFDerivAt).fderiv] at h₁
  exact DFunLike.congr_fun h₁.symm v

lemma eOne_rotLift (hu : u ≠ 0) : eOne (rotLift a t u) = Kerr.rot a t (eOne u) := by
  unfold eOne
  rw [horiz_rotLift, fderiv_n_rotLift a t hu]

lemma eTwo_rotLift (hu : u ≠ 0) : eTwo (rotLift a t u) = Kerr.rot a t (eTwo u) := by
  unfold eTwo
  rw [horiz_rotLift, ← rotLift_smul, fderiv_n_rotLift a t hu]

lemma dyad_rotLift (hu : u ≠ 0) (x : V 3) :
    dyad (rotLift a t u) (Kerr.rot a t x) = dyad u x := by
  unfold dyad
  rw [eOne_rotLift a t hu, eTwo_rotLift a t hu, Kerr.dot_rot, Kerr.dot_rot]

lemma axial_rotLift (hu : u ≠ 0) : axial a (rotLift a t u) = axial a u := by
  have h := dyad_rotLift a t hu a
  rw [Kerr.rot_axis] at h
  unfold axial
  rw [h]

lemma vertForm_rotLift (hu : u ≠ 0) (v : Q) :
    vertForm (rotLift a t u) (rotLift a t v) = vertForm u v := by
  conv_lhs => rw [← vert_z_decomp hu v]
  rw [map_add, rotLift_smul, rotLift_smul, ← horiz_rotLift,
    map_add, vertForm_vertical (rotLift_ne_zero a t hu), vertForm_horiz, add_zero]

lemma aForm_rotLift (hu : u ≠ 0) (v : Q) :
    aForm (rotLift a t u) (rotLift a t v) = aForm u v := by
  rw [aForm_eq, vertForm_rotLift a t hu, aForm_eq]

lemma zForm_rotLift (hu : u ≠ 0) (v : Q) :
    zForm (rotLift a t u) (rotLift a t v) = zForm u v := by
  rw [← dyad_fderiv_n (rotLift_ne_zero a t hu), fderiv_n_rotLift a t hu,
    dyad_rotLift a t hu, dyad_fderiv_n hu]

set_option linter.unusedVariables false in
lemma vertForm_spinCross (hu : u ≠ 0) :
    vertForm u (spinCross a u) = -I/2 * Complex.ofReal (a ⬝ᵥ n u) := by
  rw [dotProduct, Fin.sum_univ_three]
  apply spin_cext
  vring

lemma aForm_spinCross (hu : u ≠ 0) :
    aForm u (spinCross a u) = I/2 * Complex.ofReal (a ⬝ᵥ n u) := by
  rw [aForm_eq, vertForm_spinCross a hu]
  generalize a ⬝ᵥ n u = b
  apply spin_cext
  vring

lemma fderiv_n_spinCross (hu : u ≠ 0) :
    fderiv ℝ n u (spinCross a u) = a ⨯₃ n u := by
  have dr := hasDerivAt_rotLift a 0 u
  rw [rotLift_zero] at dr
  have dn : HasFDerivAt n (fderiv ℝ n u) (rotLift a 0 u) := by
    rw [rotLift_zero]
    exact (differentiableAt_n hu).hasFDerivAt
  have h := dn.comp_hasDerivAt (f := fun t => rotLift a t u) 0 dr
  have h' := Kerr.hasDerivAt_rot a 0 (n u)
  rw [Kerr.rot_zero] at h'
  exact h.unique (h'.congr_of_eventuallyEq (.of_forall fun t => n_rotLift a t u))

lemma zForm_spinCross (hu : u ≠ 0) :
    zForm u (spinCross a u) = axial a u := by
  rw [← dyad_fderiv_n hu, fderiv_n_spinCross a hu, axial_eq hu]

/-! ### Pullback by rotations of variable duration -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {T : E → ℝ} {U : E → Q}

lemma contDiffAt_rotLift {m : ℕ∞ω} {A : E → V 3} (hA : ContDiffAt ℝ m A x)
    (hT : ContDiffAt ℝ m T x) (hU : ContDiffAt ℝ m U x) :
    ContDiffAt ℝ m (fun y => rotLift (A y) (T y) (U y)) x := by
  exact ((contDiff_rotLift m).contDiffAt.comp x (hA.prodMk hT)).clm_apply hU

lemma fderiv_rotLift (hT : DifferentiableAt ℝ T x) (hU : DifferentiableAt ℝ U x) (v : E) :
    fderiv ℝ (fun y => rotLift a (T y) (U y)) x v =
    rotLift a (T x) (fderiv ℝ U x v + fderiv ℝ T x v • spinCross a (U x)) := by
  have d := (((hasDerivAt_rotLiftCL a (T x)).hasFDerivAt.comp x hT.hasFDerivAt).clm_apply
    hU.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (rotLift a ∘ T) y (U y)) x v = _
  rw [d]
  change rotLift a (T x) (fderiv ℝ U x v) +
    fderiv ℝ T x v • spinCross a (rotLift a (T x) (U x)) = _
  rw [map_add, map_smul, rotLift_comm]

lemma vertForm_fderiv_rotLift (hT : DifferentiableAt ℝ T x) (hU : DifferentiableAt ℝ U x)
    (hu : U x ≠ 0) (v : E) :
    vertForm (rotLift a (T x) (U x)) (fderiv ℝ (fun y => rotLift a (T y) (U y)) x v) =
    vertForm (U x) (fderiv ℝ U x v) +
      -I/2 * Complex.ofReal (a ⬝ᵥ n (U x)) * Complex.ofReal (fderiv ℝ T x v) := by
  rw [fderiv_rotLift a hT hU, vertForm_rotLift a _ hu, map_add, map_smul, vertForm_spinCross a hu,
    Complex.real_smul, mul_comm (Complex.ofReal (fderiv ℝ T x v))]

lemma zForm_fderiv_rotLift (hT : DifferentiableAt ℝ T x) (hU : DifferentiableAt ℝ U x)
    (hu : U x ≠ 0) (v : E) :
    zForm (rotLift a (T x) (U x)) (fderiv ℝ (fun y => rotLift a (T y) (U y)) x v) =
    zForm (U x) (fderiv ℝ U x v) +
      axial a (U x) * Complex.ofReal (fderiv ℝ T x v) := by
  rw [fderiv_rotLift a hT hU, zForm_rotLift a _ hu, map_add, map_smul, zForm_spinCross a hu,
    Complex.real_smul, mul_comm (Complex.ofReal (fderiv ℝ T x v))]

lemma aForm_fderiv_rotLift (hT : DifferentiableAt ℝ T x) (hU : DifferentiableAt ℝ U x)
    (hu : U x ≠ 0) (v : E) :
    aForm (rotLift a (T x) (U x)) (fderiv ℝ (fun y => rotLift a (T y) (U y)) x v) =
    aForm (U x) (fderiv ℝ U x v) +
      I/2 * Complex.ofReal (a ⬝ᵥ n (U x)) * Complex.ofReal (fderiv ℝ T x v) := by
  rw [fderiv_rotLift a hT hU, aForm_rotLift a _ hu, map_add, map_smul, aForm_spinCross a hu,
    Complex.real_smul, mul_comm (Complex.ofReal (fderiv ℝ T x v))]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
