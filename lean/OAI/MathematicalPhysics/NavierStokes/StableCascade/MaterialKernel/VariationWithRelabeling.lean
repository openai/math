module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.Chain

/-!
# Variation with relabeling

Two properties of `IncompressibleFlow.VolumePreserving.Motion.D`:
its expression through a spatial derivative of the deformation gradient,
and that it is tangent to `det = 1`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace StableCascade.MaterialKernel

open Analysis.AsymptoticField Set Matrix Function
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

variable [Scale]

variable {a : Aperture} {m : Motion}
  {v : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {t : 𝓡}

namespace Controls
variable (hc : Controls a m)
include hc

theorem A_regular : Regular (uncurry m.A) := hc.regular_F.jacobianWithin_slice isOpen_univ

theorem dA_regular : Regular (uncurry m.dA) := hc.regular_Y.jacobianWithin_slice isOpen_univ

theorem Z_formula (hv : RegularAt v x) (t) :
    jacobianWithin univ (m.Z v t) x = m.dA t x + dirDerivWithin univ (v x)
      (m.A t) x + m.A t x * jacobianWithin univ v x := by
  have hf : RegularAt (m.F t) x := hc.regular_F.atPoint.holdLeft
  have hy : RegularAt (m.Y t) x := hc.regular_Y.atPoint.holdLeft
  unfold Motion.Z Motion.A Motion.dA
  refine ext_of_mulVec_single (fun _ => ?_)
  rw [jacobianWithin_mulVec, hy.cdr.dirDerivWithin_add (hf.cjac.cdr.mulVec hv.cdr),
    hf.cjac.cdr.dirDerivWithin_mulVec hv.cdr,
      hf.dirDerivWithin_of_jacobianWithin, hf.dirDerivWithin_comm,
    add_mulVec, add_mulVec, jacobianWithin_mulVec (f := m.Y t),
      hf.dirDerivWithin_of_jacobianWithin, ← mulVec_mulVec,
    jacobianWithin_mulVec (f := v), add_assoc]

theorem D_formula (hv : RegularAt v x) (t) :
    m.D v t x = m.dA t x + dirDerivWithin univ (v x) (m.A t) x +
      m.A t x * (jacobianWithin univ v x - ((jacobianWithin univ v x).trace / 3) • 1) := by
  rw [Motion.D, hc.Z_formula hv, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    add_sub_assoc]

end Controls

theorem trace_dirDerivWithin_of_det {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {A : X → AsymptoticMatrix3} {S : Set X} {p : X} (hu : UniqueDiffOn 𝓡 S) (hp : p ∈ S)
    (h : DifferentiableAt 𝓡 A p) (hd : ∀ x ∈ S, (A x).det = 1) (w : X) :
    (dirDerivWithin univ w A p * (A p)⁻¹).trace = 0 := by
  have he : dirDerivWithin univ w A p = dirDerivWithin S w A p := by
    rw [dirDerivWithin_univ]
    exact congrArg (· w) (fderivWithin_eq_fderiv (hu p hp) h).symm
  rw [trace_mul_comm, inv_of_det_one (hd p hp), he,
    ← dirDerivWithin_detWithin (hu p hp) h.differentiableWithinAt]
  have e : EqOn (fun x => (A x).det) (fun _ => 1) S := fun x => hd x
  exact (cds_congr e hp [w]).trans (dirDerivWithin_const _ _)

private theorem trace_last {A : AsymptoticMatrix3} (hd : A.det = 1) (V : AsymptoticMatrix3) :
    (A * (V - (V.trace / 3) • 1) * A⁻¹).trace = 0 := by
  have h : IsUnit A.det := hd.symm ▸ isUnit_one
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ h, trace_sub, trace_smul, trace_one,
    smul_eq_mul, Fintype.card_fin]
  rw [show (↑(3 : ℕ) : 𝓡) = 3 by norm_num,
    div_mul_cancel₀ _ (by norm_num), sub_self]

theorem Controls.D_traceless (hc : Controls a m) (hv : RegularAt v x)
    (ht : t ∈ m.I) (hx : x ∈ a.domain) :
    (m.D v t x * (m.A t x)⁻¹).trace = 0 := by
  have hr : RegularAt (m.A t) x := hc.A_regular.atPoint.holdLeft
  rw [hc.D_formula hv, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add,
    hc.tangent t ht x hx,
      trace_dirDerivWithin_of_det a.isOpen_domain.uniqueDiffOn hx hr.diff (hc.det t ht),
    trace_last (hc.det t ht x hx), add_zero, add_zero]

end StableCascade.MaterialKernel

end

end OAI.MathematicalPhysics.NavierStokes
