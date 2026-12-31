module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Output
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Background

/-!
# Physical coframes

Write the vacuum equations for a coframe and a Lorentz connection in
the form
* torsion T zero,
* H zero, where H is curvature and dual curvature wedged into the
  coframe.

`tors` is the lower part of T in reduction and `hout` reads H as an
evolution equation plus a charge. We use CEFE form conventions throughout.

In packed coordinates, the coframe matrix acts on coordinate columns.
It factors as `m * P`: the matrix `m` acts in auxiliary components.
Form expressions in reduction are stored in auxiliary components;
pull by `P` to recover coordinate components. Internal indices are
unaffected in this conversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.CEFE

open SmoothBranching.CEFE.Wave

namespace Reduction

def torsionAt (m : V 4 → Mat 4 4) (z : V 4) (a : Spin) : Two (V 4) :=
  tors (m z) (a, d₁ (parts (fun z => colegs (m z)) z))

def curvAt (a : V 4 → Spin) (z : V 4) : Two LorAlg :=
  d₁ (parts a z) + lSquare (a z)

def spinOf (m : V 4 → Mat 4 4) (z : V 4) : Spin :=
  Classical.epsilon fun a => torsionAt m z a = 0

lemma frame_mul_block {m : Mat 4 4} {F : Mat 3 3} (hm : TimeFrame m)
    (h : F.det ≠ 0) : TimeFrame (m * block F) where
  det := by rw [Matrix.det_mul, block_det]; exact mul_ne_zero hm.det h
  dt := by rw [inv_mul_block_zero _ h]; exact hm.dt

lemma row_mul_block (m : Mat 4 4) (F : Mat 3 3) (i : Fin 4) (j : Fin 3) :
    (m * block F) i j.succ = ∑ k, m i k.succ * F k j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma slice_mul_block (m : Mat 4 4) (F : Mat 3 3) :
    sliceMetric (m * block F) = sliceMetric m * F :=
  Matrix.ext fun _ _ => row_mul_block ..

lemma adapt_mul_block {m : Mat 4 4} {F : Mat 3 3} (hm : Adapt m)
    (h : F.det ≠ 0) : Adapt (m * block F) where
  toTimeFrame := frame_mul_block hm.toTimeFrame h
  hor := by
    funext j
    have he (k : Fin 3) : m 0 k.succ = 0 := congrFun hm.hor k
    simp [tail, row_mul_block, he]

end Reduction

namespace Auxiliary
open SmoothBranching.Extensions

open Reduction SmoothBranching.Micro

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

/-- Pullback from auxiliary to coordinate components of forms. -/
def P (x : V 3) : Mat 4 4 := block (a.F x)

/-- Background coframe, auxiliary components. -/
def m (z : V 4) : Mat 4 4 := a.e z * (a.P (sp z))⁻¹

/-- Spatial covector in auxiliary components. -/
def ξ (x η : V 3) : V 3 := (a.F x)⁻¹ᵀ *ᵥ η

/-- Background spin connection, coordinate components. -/
def γ (z : V 4) : Spin := spinOf a.e z

/-- Background curvature, auxiliary components. -/
def r (z : V 4) : Two LorAlg := pull₂ (a.P (sp z))⁻¹ (curvAt a.γ z)

/-- Updated coframe, auxiliary components. -/
def mNew (z : V 4) (e : Leg) : Mat 4 4 := a.m z + legsMat e

open _root_.Matrix

lemma P_pos (x) : 0 < (a.P x).det := by rw [P, block_det]; exact a.F_pos x

lemma P_cd : ContDiff ℝ ∞ a.P := cd_block.comp a.F_cd

lemma P_per : TPer a.P := fun x k => congrArg Reduction.block (a.F_per x k)

lemma P_inv (x) : (a.P x)⁻¹ = Reduction.block ((a.F x)⁻¹) :=
  (block_inv _ (a.F_pos x).ne').symm

lemma m_decomp (z) : a.m z * a.P (sp z) = a.e z := by
  rw [m, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.P_pos _).ne'), mul_one]

lemma m_adapt (z) : Adapt (a.m z) := by
  rw [m, P_inv]
  apply adapt_mul_block (a.adapt z)
  rw [det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (a.F_pos _).ne'

lemma m_init (x) : sliceMetric (a.m (tx 0 x)) = 1 := by
  rw [m, sp_tx, P_inv, slice_mul_block, a.e_init,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.F_pos _).ne')]

lemma m_cd : ContDiff ℝ ∞ a.m :=
  a.e_cd.matrix_mul ((a.P_cd.matrix_inv fun _ => (a.P_pos _).ne').comp contDiff_sp)

lemma m_per (t) : TPer (fun x => a.m (tx t x)) := by
  intro x k
  simp only [m, sp_tx, a.e_per t x k, a.P_per x k]

lemma m_tail {t} (h : 2 < |t|) (x) : a.m (tx t x) = a.m (tx 3 x) := by
  simp only [m, sp_tx, a.e_tail h]

lemma ξ_decomp (x η) : (a.F x)ᵀ *ᵥ a.ξ x η = η := by
  rw [ξ, mulVec_mulVec, ← transpose_mul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.F_pos _).ne'), transpose_one, one_mulVec]

lemma ξ_ne (x) {η} (h : η ≠ 0) : a.ξ x η ≠ 0 := by
  contrapose! h
  rw [← a.ξ_decomp x η, h, mulVec_zero]

lemma ξ_smul (x) (r : ℝ) (η) : a.ξ x (r • η) = r • a.ξ x η := mulVec_smul ..

lemma ξ_neg (x η) : a.ξ x (-η) = -a.ξ x η := mulVec_neg ..

lemma ξ_cd : ContDiff ℝ ∞ (Function.uncurry a.ξ) :=
  (((a.F_cd.matrix_inv fun _ => (a.F_pos _).ne').matrix_transpose).comp contDiff_fst).matrix_mulVec
    contDiff_snd

lemma ξ_per : TPer a.ξ := by
  intro x k
  funext η
  rw [ξ, a.F_per x k, ξ]

lemma mNew_zero (z) : a.mNew z 0 = a.m z := add_zero _

end Auxiliary

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
