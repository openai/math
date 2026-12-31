module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
import Mathlib.Analysis.Calculus.ContDiff.Operations
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic

/-!
# Energy and sign of the AP blocks

The quadratic form of the tridiagonal block splits as a sum of Hermitian
forms on consecutive pairs. This immediately gives the sign on the whole
causal cone, including the characteristic normal rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace TriDiag

variable (x y : ℝ) (z : ℂ) (u : Fin 5 → ℂ)

public lemma block_apply (j : Fin 5) :
    block x y z u j =
      (if j.val < 4 then x * u j - z * u (j + 1) else 0) +
      (if 0 < j.val then y * u j - conj z * u (j - 1) else 0) := by
  simp only [block, ContinuousLinearMap.pi_apply, add_apply]
  split_ifs <;> rfl

public lemma dot_energy : PDE.IsEnergy dot :=
  ⟨fun a b => real_inner_comm b a, fun _ h => real_inner_self_pos.mpr h⟩

public lemma psiDot_energy : PDE.IsEnergy psiDot := dot_energy.pi _

private lemma dot_eq (a b : ℂ) : dot a b = a.re * b.re + a.im * b.im := by
  change inner ℝ a b = _
  simp; ring

private def edge (x y : ℝ) (z a b c d : ℂ) : ℝ :=
  dot (x * a - z * b) c + dot (y * b - conj z * a) d

private lemma edge_symm (a b c d) :
    edge x y z a b c d = edge x y z c d a b := by
  simp [edge, dot_eq]; ring

private lemma edge_square (a b) :
    x * edge x y z a b a b =
      Complex.normSq (x * a - z * b) + (x * y - Complex.normSq z) * Complex.normSq b := by
  simp [edge, dot_eq, Complex.normSq_apply]
  ring

private lemma energy_eq (v : Fin 5 → ℂ) :
    psiDot (block x y z u) v =
      ∑ j : Fin 4, edge x y z (u j.castSucc) (u j.succ) (v j.castSucc) (v j.succ) := by
  have step (j : Fin 4) : j.castSucc + 1 = j.succ := by fin_cases j <;> rfl
  have prev (j : Fin 4) : j.succ - 1 = j.castSucc := by fin_cases j <;> rfl
  simp only [psiDot, PDE.piEnergy_apply, block_apply, map_add, add_apply, edge,
    Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]; simp [step]
  · rw [Fin.sum_univ_succ]; simp [prev]

public lemma block_sym : PDE.IsSym psiDot (block x y z) := by
  intro u v
  rw [psiDot_energy.1 u _, energy_eq, energy_eq]
  exact Finset.sum_congr rfl fun _ _ => edge_symm ..

variable {x y z} {a b : ℂ}

private lemma edge_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Complex.normSq z ≤ x * y) :
    0 ≤ edge x y z a b a b := by
  rcases hx.eq_or_lt with h0 | hx
  · subst x
    rw [zero_mul] at h
    have : z = 0 := Complex.normSq_eq_zero.mp (le_antisymm h (Complex.normSq_nonneg _))
    subst z
    simp only [edge, map_zero, Complex.ofReal_zero, zero_mul, sub_zero, zero_apply,
      zero_add, ← Complex.real_smul, map_smul, smul_apply, smul_eq_mul]
    exact mul_nonneg hy (dot_energy.nonneg _)
  refine nonneg_of_mul_nonneg_right ?_ hx
  rw [edge_square]
  exact add_nonneg (Complex.normSq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _))

private lemma edge_pos (hx : 0 < x) (h : Complex.normSq z < x * y) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < edge x y z a b a b := by
  refine pos_of_mul_pos_right ?_ hx.le
  rw [edge_square]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [mul_zero, sub_zero, Complex.normSq_zero, mul_zero, add_zero]
    exact Complex.normSq_pos.mpr (mul_ne_zero (by exact_mod_cast hx.ne')
      (hab.resolve_right (not_not.mpr rfl)))
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
      (mul_pos (sub_pos.mpr h) (Complex.normSq_pos.mpr hb))

public lemma block_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Complex.normSq z ≤ x * y) :
    0 ≤ psiDot (block x y z u) u := by
  rw [energy_eq]
  exact Finset.sum_nonneg fun _ _ => edge_nonneg hx hy h

public lemma block_pos (hx : 0 < x) (h : Complex.normSq z < x * y) (hu : u ≠ 0) :
    0 < psiDot (block x y z u) u := by
  have hy := pos_of_mul_pos_right ((Complex.normSq_nonneg _).trans_lt h) hx.le
  rw [energy_eq]
  refine Finset.sum_pos' (fun _ _ => edge_nonneg hx.le hy.le h.le) ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  cases j using Fin.cases with
  | zero => exact ⟨0, Finset.mem_univ _, edge_pos hx h (.inl hj)⟩
  | succ j => exact ⟨j, Finset.mem_univ _, edge_pos hx h (.inr hj)⟩

public lemma block_add (x y : ℝ) (z : ℂ) (x' y' : ℝ) (z' : ℂ) :
    block (x + x') (y + y') (z + z') = block x y z + block x' y' z' := by
  apply ContinuousLinearMap.ext; intro u; funext j
  simp only [block_apply, map_add, Complex.ofReal_add, add_apply, Pi.add_apply]
  split_ifs <;> ring

public lemma block_smul (a x y : ℝ) (z : ℂ) :
    block (a * x) (a * y) (a • z) = a • block x y z := by
  apply ContinuousLinearMap.ext; intro u; funext j
  simp only [block_apply, Complex.real_smul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
    smul_apply, Pi.smul_apply]
  split_ifs <;> ring

end TriDiag

public lemma Conn.isEnergy : PDE.IsEnergy Conn.energy :=
  (PDE.exists_isEnergy Conn).choose_spec

namespace State
open TriDiag

public section

lemma energy_apply (u v : State) :
    energy u v = Conn.energy u.conn v.conn + psiDot u.psi v.psi := rfl

lemma isEnergy : PDE.IsEnergy energy := by
  refine ⟨fun u v => ?_, fun u hu => ?_⟩
  · rw [energy_apply, energy_apply, Conn.isEnergy.1, psiDot_energy.1]
  · rw [energy_apply]
    rcases eq_or_ne u.conn 0 with hc | hc
    · exact add_pos_of_nonneg_of_pos (Conn.isEnergy.nonneg _)
        (psiDot_energy.2 _ fun hp => hu (State.ext hc hp))
    · exact add_pos_of_pos_of_nonneg (Conn.isEnergy.2 _ hc) (psiDot_energy.nonneg _)

variable (x y : ℝ) (z : ℂ) (u : State)

lemma symBlock_conn : (symBlock x y z u).conn = x • u.conn := rfl
lemma symBlock_psi : (symBlock x y z u).psi = block x y z u.psi := rfl

lemma symBlock_ψ {j : ℕ} (h : j < 5) :
    (symBlock x y z u).ψ j =
      (if j < 4 then x * u.ψ j - z * u.ψ (j + 1) else 0) +
      (if 0 < j then y * u.ψ j - conj z * u.ψ (j - 1) else 0) := by
  unfold ψ
  rw [dite_eq_left h, symBlock_psi, block_apply]
  interval_cases j <;> rfl

lemma symBlock_sym : PDE.IsSym energy (symBlock x y z) := by
  intro u v
  simp only [energy_apply, symBlock_conn, symBlock_psi, map_smul, smul_apply, block_sym x y z u.psi]

lemma symBlock_add (x' y' : ℝ) (z' : ℂ) :
    symBlock (x + x') (y + y') (z + z') = symBlock x y z + symBlock x' y' z' := by
  apply ContinuousLinearMap.ext; intro u; apply State.ext
  · rw [symBlock_conn, add_smul]; rfl
  · rw [symBlock_psi, block_add]; rfl

lemma symBlock_smul (a : ℝ) :
    symBlock (a * x) (a * y) (a • z) = a • symBlock x y z := by
  apply ContinuousLinearMap.ext; intro u; apply State.ext
  · rw [symBlock_conn, mul_smul]; rfl
  · rw [symBlock_psi, block_smul]; rfl

variable {x y z}

lemma symBlock_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Complex.normSq z ≤ x * y) :
    0 ≤ energy (symBlock x y z u) u := by
  rw [energy_apply, symBlock_conn, symBlock_psi, map_smul, smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg hx (Conn.isEnergy.nonneg _)) (block_nonneg _ hx hy h)

lemma symBlock_pos (hx : 0 < x) (h : Complex.normSq z < x * y) (hu : u ≠ 0) :
    0 < energy (symBlock x y z u) u := by
  have hy := pos_of_mul_pos_right ((Complex.normSq_nonneg _).trans_lt h) hx.le
  rw [energy_apply, symBlock_conn, symBlock_psi, map_smul, smul_apply, smul_eq_mul]
  rcases eq_or_ne u.conn 0 with hc | hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le (Conn.isEnergy.nonneg _))
      (block_pos _ hx h fun hp => hu (State.ext hc hp))
  · exact add_pos_of_pos_of_nonneg (mul_pos hx (Conn.isEnergy.2 _ hc))
      (block_nonneg _ hx.le hy.le h.le)

lemma cd_symBlock {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × ℝ × ℂ => symBlock z.1 z.2.1 z.2.2) := by
  let L : (ℝ × ℝ × ℂ) →ₗ[ℝ] (State →L[ℝ] State) :=
    { toFun := fun z => symBlock z.1 z.2.1 z.2.2
      map_add' := fun _ _ => symBlock_add ..
      map_smul' := fun _ _ => symBlock_smul .. }
  exact L.toContinuousLinearMap.contDiff

end
end State

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
