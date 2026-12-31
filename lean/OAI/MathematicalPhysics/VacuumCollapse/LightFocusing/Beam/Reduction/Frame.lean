module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Turns
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Wave.SymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Change of spatial basis

A spatial matrix F identifies local coordinates with an auxiliary orthonormal
basis (not necessarily orthonormal for the physical metric). Spatial covectors
pull back by Fᵀ; spacetime forms by `block F`. The internal Lorentz indices are
unchanged here. We record naturality of some wave and reduction operations
under this identification. These are pointwise rules; F can vary with position.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave

section Forms

variable {E : Type} [AddCommGroup E] [Module ℝ E] (F : Mat 3 3)

/-- Spatial one-form pullback. -/
def spPull (a : Sp3 E) : Sp3 E := fun i => ∑ j, F j i • a j

lemma spPull_real (x : V 3) : spPull F x = Fᵀ *ᵥ x := rfl

lemma spPull_one (a : Sp3 E) : spPull 1 a = a := by
  funext i; simp [spPull, Matrix.one_apply]

lemma spPull_mul (G : Mat 3 3) (a : Sp3 E) :
    spPull (F * G) a = spPull G (spPull F a) := by
  funext i
  simp only [spPull, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma pull₁_block_zero (a : Frm E) :
    pull₁ (block F) a 0 = a 0 := by
  rw [pull₁, push, sum4_eq, Fin.sum_univ_succ]; simp

lemma tail_pull₁_block (a : Frm E) :
    tail (pull₁ (block F) a) = spPull F (tail a) := by
  funext i
  rw [tail, pull₁, push, sum4_eq, Fin.sum_univ_succ, spPull]
  simp [tail]

lemma pull₁_block_join (x : E) (a : Sp3 E) :
    pull₁ (block F) (join x a) = join x (spPull F a) := by
  rw [← join_tail (pull₁ _ _), pull₁_block_zero, tail_pull₁_block, tail_join]
  rfl

lemma pull₂_block_mix (r : Two E) :
    (pull₂ (block F) r).1 = spPull F r.1 := by
  have get (r : Two E) (i : Fin 3) : r.get 0 i.succ = r.1 i := by
    fin_cases i <;> rfl
  funext i
  rw [← get, pull₂_get]
  simp only [sum4_eq, Fin.sum_univ_succ (n := 3), block_tt, block_xt, block_tx, block_xx,
    get, spPull, one_smul, zero_smul, zero_add, Finset.sum_const_zero, add_zero]

lemma pull₂_block_sp (r : Two E) :
    (pull₂ (block F) r).2 = spPull F.adjugateᵀ r.2 := by
  have hr (q : Two ℝ) : (pull₂ (block F) q).2 = spPull F.adjugateᵀ q.2 := by
    rw [Matrix.adjugate_fin_three]
    unfold spPull
    simp only [Fin.sum_univ_three]
    vring
  funext i
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro L
  change (map₂ L (pull₂ (block F) r)).2 i = L _
  rw [← pull₂_map₂_linear, hr]
  simp [spPull, map₂]

lemma pull₃_block_zero (h : F.det ≠ 0) (y : Tri E) :
    pull₃ (block F) y 0 = F.det • y 0 := by
  rw [pull₃_inv_formula _ (by rwa [block_det]), ← block_inv _ h, block_det,
    Pi.smul_apply, push, sum4_eq, Fin.sum_univ_succ]
  simp

end Forms

section Waves

variable (m : Mat 4 4)

lemma colegs_mul (P : Mat 4 4) :
    colegs (m * P) = pull₁ P (colegs m) :=
  congrArg colegs (legsMat_pull P (colegs m)).symm

lemma polForm_mul (P : Mat 4 4) (n v) :
    polForm (m * P) n v = pull₁ P (polForm m n v) := pull₁_mul _ _ _

lemma waveA_mul (P : Mat 4 4) (t n v) :
    waveA (m * P) t n v = pull₁ P (waveA m t n v) := by
  unfold waveA; rw [polForm_mul]
  generalize polForm m n v = w
  generalize rayInt t n = k
  vring

lemma readAt_mul {P : Mat 4 4} (h : P.det ≠ 0) (y) :
    readAt (m * P) (pull₃ P y) = readAt m y := by
  unfold readAt
  rw [← pull₃_mul, Matrix.mul_inv_rev, ← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mul]

variable {F : Mat 3 3} (h : F.det ≠ 0)
include h

lemma inv_mul_block_zero : (m * block F)⁻¹ 0 = m⁻¹ 0 := by
  funext j
  rw [Matrix.mul_inv_rev, ← block_inv _ h, Matrix.mul_apply, Fin.sum_univ_succ]
  simp

lemma EA_mul_block (y : Tri HP) :
    EA (m * block F) (pull₃ (block F) y) = spPull F (EA m y) := by
  unfold EA
  rw [readAt_mul _ (by rwa [block_det])]
  unfold timeSolve
  rw [inv_mul_block_zero m h, pull₁_mul, tail_pull₁_block]

lemma left_mul_block (t n x) :
    left (m * block F) t n (spPull F x) = left m t n x := by
  unfold left readWave
  rw [← pull₁_block_join, ← pull₁_mul, Matrix.mul_inv_rev, ← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by rwa [block_det])), one_mul]

end Waves

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
