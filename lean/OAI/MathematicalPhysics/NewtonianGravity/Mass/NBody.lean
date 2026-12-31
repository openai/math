module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBodyDefs
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

/-!
# Hamiltonian structure of Newtonian gravity
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

open Symp

variable {ι : Type} [Fintype ι] {d : ℕ}
  {x : Phase ι d} {m : Mass ι} {t : ℝ}

theorem isSkew_symp (m : Mass ι) (d : ℕ) : IsSkew (m.symp d) :=
  isSkew_ofPairing _

theorem Pos.isSymp (hm : m.Pos) (d : ℕ) : IsSymp (m.symp d) :=
  isSymp_ofPairing
    (fun q h => by_contra fun hq => (hm.inertia_pos hq).ne' (h q))
    (fun q h => by_contra fun hq => (hm.inertia_pos hq).ne' (h q))

/-- The Hamiltonian equation, with velocity (rather than momentum) coordinates. -/
theorem hasFDerivAt_H (m : Mass ι) (hx : x ∈ ordinary) :
    HasFDerivAt m.H (m.symp d ((m.vf d).vec x)) x := by
  refine (m.differentiableAt_H hx).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  rw [m.fderiv_H_apply hx, m.symp_apply, m.pairing_comm y.1]
  rfl

theorem Pos.ham_H (hm : m.Pos) (hx : x ∈ ordinary) :
    ham (fun _ => m.symp d) m.H x = (m.vf d).vec x :=
  ham_eq (hm.isSymp d) (m.hasFDerivAt_H hx)

theorem preserves_flow (m : Mass ι) (ht : t ∈ (m.vf d).times x) :
    Preserves (m.symp d) (m.symp d) (fderiv ℝ ((m.vf d).flow t) x) :=
  preserves_flow_const (m.vf d) (m.isSkew_symp d) (fun _ => m.hasFDerivAt_H) ht

theorem Pos.det_flow (hm : m.Pos) (ht : t ∈ (m.vf d).times x) :
    (fderiv ℝ ((m.vf d).flow t) x).det = 1 :=
  (m.preserves_flow ht).det (hm.isSymp d)

/-! ### Coordinate changes -/

theorem preserves_similarity (m : Mass ι) (d : ℕ) (a : ℝ) :
    Preserves (a • (m.symp d)) (m.symp d) (similarity a) := by
  have h : a⁻¹ * a^2 = a := by
    rw [sq]
    by_cases ha : a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  intro x y
  simp only [smul_apply, symp_apply, similarity_fst, similarity_snd,
    map_smul, smul_sub, smul_smul, h]

theorem Pos.symp_split [Nonempty ι] (hm : m.Pos) (x y : Phase ι d) :
    m.symp d x y = m.symp d (m.centralPhase x) (m.centralPhase y) +
      canon (V d) (m.com x) (m.com y) := by
  rw [symp_apply, symp_apply, canon_apply,
      hm.pairing_split x.1, hm.pairing_split y.1, add_sub_add_comm]
  simp only [centralPhase_fst, centralPhase_snd, com_apply, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← sq, Real.sq_sqrt hm.total_pos.le]

/-! ### Angular momentum -/

theorem pairing_spin_left (m : Mass ι) (A : Biv d) (x y : Config ι d) :
    m.pairing (rotateConfig (spin A) x) y = ⟪A, m.form wedge x y⟫ := by
  simp only [pairing_apply, rotateConfig_apply, inner_spin_left, form_apply, inner_sum,
             real_inner_smul_right]

/-- Angular momentum is a moment map for rotations. -/
theorem symp_rotate (m : Mass ι) (A : Biv d) (x y : Phase ι d) :
    m.symp d (rotatePhase (spin A) x) y = ⟪A, fderiv ℝ m.J x y⟫ := by
  rw [symp_apply, rotatePhase_fst, rotatePhase_snd,
      m.pairing_comm y.1, pairing_spin_left, pairing_spin_left,
      fderiv_J_apply, m.form_wedge_swap y.1, inner_add_right,
      inner_neg_right, add_comm, sub_eq_add_neg]

end OAI.MathematicalPhysics.NewtonianGravity.Mass
