module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame

/-!
# Angular stencil for a four-wave interaction

The frequencies can be arranged in a rectangle in a little patch of
the sky. We use a fixed aspect ratio (chosen for nonvanishing of the
scattering amplitude). Frame, scale and frequency magnitude are free.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix

structure Stencil where
  a : ℝ
  b : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  unit : a^2 + b^2 = 1

namespace Stencil
open SmoothBranching

variable (s : Stencil)

def corner : Fin 4 → V 2 :=
  ![![s.a,s.b], ![-s.a,-s.b], ![s.a,-s.b], ![-s.a,s.b]]

def dir (r : ℝ) (i : Fin 4) : V 3 :=
  ![r * s.corner i 0, r * s.corner i 1, √(1-r^2)]

def sign : Fin 4 → ℝ := ![1,1,-1,-1]

/-- Valid quadruple of *signed* frequencies (covectors). -/
def IsValid (G : Mat 4 4) (ξ : Fin 4 → V 4) : Prop :=
  ∃ (F : Mat 4 4) (r c : ℝ), r ∈ Set.Ioc (0:ℝ) 1 ∧ c ≠ 0 ∧ pull G F = eta 4 ∧
    ∀ i, Fᵀ *ᵥ ξ i = (sign i * c) • tx 1 (-s.dir r i)

theorem sign_cases (i : Fin 4) : sign i = 1 ∨ sign i = -1 := by
  fin_cases i
  exact .inl rfl
  exact .inl rfl
  exact .inr rfl
  exact .inr rfl

theorem sign_ne_zero (i : Fin 4) : sign i ≠ 0 := by
  rcases sign_cases i with h|h <;> simp [h]

theorem corner_sq (i : Fin 4) : s.corner i 0^2 + s.corner i 1^2 = 1 := by
  fin_cases i <;> simp [corner, s.unit]

theorem dir_sum (r : ℝ) :
    s.dir r 0 + s.dir r 1 = s.dir r 2 + s.dir r 3 := by
  funext i
  fin_cases i
  · rfl
  · change r*s.b + r*(-s.b) = r*(-s.b) + r*s.b
    exact add_comm ..
  · rfl

variable {s} {G F : Mat 4 4} {ξ : Fin 4 → V 4}

theorem frame_det (h : pull G F = eta 4) : F.det ≠ 0 :=
  (pull_det_ne_iff.mp (by rw [h, det_eta]; exact neg_ne_zero.mpr one_ne_zero)).2

theorem IsValid.balance (h : s.IsValid G ξ) : ∑ i, ξ i = 0 := by
  obtain ⟨F,r,c,_,_,hf,h⟩ := h
  have : Fᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact frame_det hf
  apply mulVec_injective_iff_det_ne.mpr this
  simp only [Matrix.mulVec_sum, h]
  rw [Matrix.mulVec_zero, Fin.sum_univ_four, add_assoc]
  simp [sign]
  rw [← neg_add, add_neg_eq_zero, ← smul_add, ← smul_add, ← tx_add, ← tx_add,
      ← neg_add, ← neg_add, dir_sum]

theorem IsValid.pull (h : s.IsValid G ξ) {A : Mat 4 4} (ha : A.det ≠ 0) :
    s.IsValid (SmoothBranching.pull G A) fun i => Aᵀ *ᵥ ξ i := by
  obtain ⟨F,r,c,hr,hc,hf,h⟩ := h
  refine ⟨A⁻¹ * F,r,c,hr,hc,?_,fun i => ?_⟩
  · rw [pull_mul, pull_pull_inv _ ha, hf]
  · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← mul_assoc, mat_mul_inv ha, one_mul, h]

theorem IsValid.smul (h : s.IsValid G ξ) {d : ℝ} (hd : 0 < d) :
    s.IsValid (d • G) ξ := by
  obtain ⟨F,r,c,hr,hc,hf,h⟩ := h
  have he := inv_ne_zero (Real.sqrt_pos.2 hd).ne'
  refine ⟨(√d)⁻¹ • F,r,_,hr,mul_ne_zero hc he,?_,fun i => ?_⟩
  · rw [pull_smul, smul_pull, inv_pow, Real.sq_sqrt hd.le, inv_smul_smul₀ hd.ne', hf]
  · rw [Matrix.transpose_smul, Matrix.smul_mulVec, h, smul_smul, mul_comm, mul_assoc]

end Stencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
