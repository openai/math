module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Spin
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Using instantaneous coordinates

Mapping literal representatives to and from pose coordinates.
Includes unit and inverse laws for clarity. Small pose perturbations near nominal move points
only slightly.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField
open scoped Matrix FastCol FastVector

namespace Raw

def put (p : Sim ℝ) (x : R3) := lin p x + WithLp.toLp 2 p.2.2

def unput (p : Sim ℝ) (x : R3) := (lin p).inverse (x - WithLp.toLp 2 p.2.2)

variable {p : Sim ℝ}

@[simp]
theorem put_id (x : R3) : put (0, 1, 0) x = x := by simp [put]

@[simp]
theorem unput_id (x : R3) : unput (0, 1, 0) x = x := by simp [unput]

theorem unput_put (h : p.2.1 ≠ 0) (x : R3) : unput p (put p x) = x := by
  rw [unput, put, add_sub_cancel_right, ← mul_apply_eq_comp, mat_inverse_mul]
  · rfl
  · exact lin_det p ▸ pow_ne_zero _ h

theorem put_unput (h : p.2.1 ≠ 0) (x : R3) : put p (unput p x) = x := by
  rw [put, unput, ← mul_apply_eq_comp, mat_mul_inverse]
  · exact sub_add_cancel _ _
  · exact lin_det p ▸ pow_ne_zero _ h

end Raw

variable [Scale]

def put (p : Sim 𝓡) (x : AsymptoticVector3) := lin p *ᵥ x + p.2.2

def unput (p : Sim 𝓡) (x : AsymptoticVector3) := (lin p)⁻¹ *ᵥ (x - p.2.2)

variable {p : Sim 𝓡}

@[simp]
theorem put_id (x : AsymptoticVector3) : put (0, 1, 0) x = x := by simp [put]

@[simp]
theorem unput_id (x : AsymptoticVector3) : unput (0, 1, 0) x = x := by simp [unput]

theorem unput_put (h : p.2.1 ≠ 0) (x : AsymptoticVector3) : unput p (put p x) = x := by
  rw [unput, put, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul, Matrix.one_mulVec]
  rw [lin_det]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ h)

theorem put_unput (h : p.2.1 ≠ 0) (x : AsymptoticVector3) : put p (unput p x) = x := by
  rw [put, unput, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv, Matrix.one_mulVec, sub_add_cancel]
  rw [lin_det]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ h)

theorem represents_put {p₀ : RepresentativeSequence (Sim ℝ)} {x₀} {x}
    (hp : Represents p₀ p) (hx : VRep x₀ x) :
    VRep (fun i => Raw.put (p₀ i) (x₀ i)) (put p x) :=
  ((represents_lin hp).apply hx).add hp.snd.snd

theorem represents_unput {p₀ : RepresentativeSequence (Sim ℝ)} {x₀} {x}
    (hp : Represents p₀ p) (hx : VRep x₀ x) (h : p.2.1 ≠ 0) :
    VRep (fun i => Raw.unput (p₀ i) (x₀ i)) (unput p x) :=
  ((represents_lin hp).inverse (lin_det p ▸ pow_ne_zero _ h)).apply (hx.sub hp.snd.snd)

open scoped Matrix.Norms.Elementwise

theorem lin_near (hp : ‖p - (0, 1, 0)‖ < 1) :
    ‖lin p - 1‖ ≤ ‖p - (0, 1, 0)‖ := by
  have : IsUltrametricDist (Sim 𝓡) := ModelVectorSpace.ultraDist
  have h : ‖((0, 1, 0) : Sim 𝓡)‖ ≤ 1 := by simp [Prod.norm_def]
  rw [← lin_id 0]
  refine (regular_lin.mono (Set.subset_univ _)).lip_on_unit_ball
    (fun _ hx => cjet_lin (JetBound.id hx fun _ => id)) h ?_
  trop [hp, h]

theorem len_near (hp : ‖p - (0, 1, 0)‖ < 1) : p.2.1 ≠ 0 := by
  have : ‖(p - (0, 1, 0)).2.1‖ < 1 := by trop [hp]
  intro h
  simp [h] at this

theorem put_near (hp : ‖p - (0, 1, 0)‖ < 1) (x : AsymptoticVector3) :
    ‖put p x - x‖ ≤ ‖p - (0, 1, 0)‖ * max 1 ‖x‖ := by
  have h : ‖(p - (0, 1, 0)).2.2‖ ≤ ‖p - (0, 1, 0)‖ := by trop []
  simp only [Prod.snd_sub, sub_zero] at h
  have g := norm_mulVec_le (lin p - 1) x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at g
  rw [put, add_sub_right_comm]
  trop [h, g, lin_near hp]

theorem unput_near (hp : ‖p - (0, 1, 0)‖ < 1) (x : AsymptoticVector3) :
    ‖unput p x - x‖ ≤ ‖p - (0, 1, 0)‖ * max 1 ‖x‖ := by
  have h := put_near hp (unput p x)
  rw [put_unput (len_near hp), norm_sub_rev] at h
  trop [hp, h]

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
