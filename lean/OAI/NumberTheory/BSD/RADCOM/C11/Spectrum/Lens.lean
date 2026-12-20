module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Pure
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.World.Coherent
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Lenses

We probe at a quaternionic column and its polar phase. Add a small
positive multiple of identity on the row test to obtain a definite
row test. On two-columns data this gives a scalar test along any
integral direction; two basis directions sum to a PD full test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open scoped Quaternion
open Energy C11EC Spectrum

variable {I : Type} [Fintype I] [DecidableEq I] {β : Beta}

namespace Spectrum

/-! ## Lenses -/

structure Lens (I : Type) where
  x : QCol I
  c : ℝ
  pos : 0 < c

namespace Lens

variable (l : Lens I)

def test (β : Beta) (z : BVec) : β.Form (I × Fin 2) :=
  β.sq (probeVec l.x z) + l.c • ∑ i, β.sq (probeVec (QMat.unitCol i) z)

def value (v : Mass I) : MonoWord I →+ ℝ :=
  monoScore v l.x + l.c • ∑ i, monoScore v (QMat.unitCol i)

omit [DecidableEq I] in
theorem value_apply (v : Mass I) (U) :
    l.value v U = monoScore v l.x U + l.c * ∑ i, monoScore v (QMat.unitCol i) U := by
  simp [value]

theorem nonneg (β : Beta) (z) : 0 ≤ l.test β z :=
  add_nonneg (β.sq_nonneg _) (smul_nonneg l.pos.le (Finset.sum_nonneg fun _ _ => β.sq_nonneg _))

theorem dot (z) (g : β.Form (I × Fin 2)) :
    (l.test β z).dot g =
    g.quad (probeVec l.x z) + l.c * ∑ i, g.quad (probeVec (QMat.unitCol i) z) := by
  rw [Form.dot_comm, test, map_add, map_smul, map_sum]
  simp only [Beta.dot_sq, smul_eq_mul]

private theorem vanish {z} {y} (h : (l.test β z).quad y ≤ 0) (i : I) :
    z 0 * y (i,0) + z 1 * y (i,1) = 0 := by
  have hs (u) : (β.sq y).quad u = (u ⬝ᵥ y)^2 := by
    rw [Form.quad, Form.bilin_eq, Beta.sq_apply, SymMat.ev_sq, dotProduct_comm, pow_two]
  rw [← β.dot_sq, dot] at h
  simp_rw [hs] at h
  have hn := le_trans (le_add_of_nonneg_left (sq_nonneg _)) h
  have hn' := nonpos_of_mul_nonpos_right hn l.pos
  have hi := ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
    (le_antisymm hn' (Finset.sum_nonneg fun _ _ => sq_nonneg _))) i (Finset.mem_univ i)
  rw [sq_eq_zero_iff, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i] at hi
  · simpa [probeVec, QMat.unitCol_apply, Fin.sum_univ_two] using hi
  · intro j _ ne; simp [probeVec, QMat.unitCol_apply, ne]
  · simp

theorem pd (β : Beta) (B : BiDir) :
    (l.test β B.z + l.test β B.w).PD := by
  apply Form.pd_iff_quad.mpr
  intro y hy
  rw [← β.sq_dot, map_add, β.sq_dot, β.sq_dot]
  by_contra! h
  apply hy
  have nn d := Form.nonneg_iff_quad.mp (l.nonneg β d) y
  ext ⟨i,j⟩
  have hz := l.vanish ((le_add_of_nonneg_right (nn _)).trans h) i
  have hw := l.vanish ((le_add_of_nonneg_left (nn _)).trans h) i
  have e (k) : (B.z k : ℝ) * B.p j + B.w k * B.r j = (if k = j then 1 else 0) := by
    exact_mod_cast B.zw_pr k j
  calc
    y (i,j) = (if 0 = j then 1 else 0) * y (i,0) + (if 1 = j then 1 else 0) * y (i,1) := by
      fin_cases j <;> simp
    _ = 0 := by
      rw [← e, ← e]
      linear_combination (B.p j : ℝ)*hz + (B.r j : ℝ)*hw

end Lens
end Spectrum

/-! ## Parallelogram and lenses -/

lemma quad_probeVec_para (g : β.Form (I × Fin 2)) (x : QCol I) :
    Para (fun z => g.quad (probeVec x z)) := by
  intro z w
  have add : probeVec x (z+w) = probeVec x z + probeVec x w :=
    funext fun _ => by simp [probeVec, add_mul]
  have sub : probeVec x (z-w) = probeVec x z - probeVec x w :=
    funext fun _ => by simp [probeVec, sub_mul]
  dsimp only
  rw [add, sub]
  simp only [Form.quad, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul]; ring

namespace Spectrum.Lens

variable (l : Lens I)

lemma para (g : β.Form (I × Fin 2)) :
    Para (fun z => (l.test β z).dot g) := by
  intro z w
  simp only [dot]
  rw [add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [show ∀ x, g.quad (probeVec x (z+w)) + g.quad (probeVec x (z-w)) =
    2 * (g.quad (probeVec x z) + g.quad (probeVec x w)) from fun x =>
      quad_probeVec_para g x z w]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, smul_eq_mul]; ring

lemma dot_add_null {g : β.Form (I × Fin 2)} (hg : g ≤ 0)
    {w} (hw : (l.test β w).dot g = 0) (z) :
    (l.test β (z+w)).dot g = (l.test β z).dot g := by
  have h := (l.para (-g)).add_null (fun t => Form.dot_nonneg (l.nonneg β t) (neg_nonneg.mpr hg))
    (y := w) (by simp [hw]) z
  simpa using h

end Spectrum.Lens

namespace Plane.Coherent

variable {g : (I → UQuat) → β.Form (I × Fin 2)}

lemma first_column (h : Coherent g) :
    ∃ H : HMat I, ∀ x, (g (probePhase x)).quad (probeVec x fstDir) = H.quad x := by
  obtain ⟨H,e⟩ := h
  refine ⟨H.pull (QMat.select (fun i => (i,0))).adj, fun x => ?_⟩
  rw [e, HMat.pull_quad]
  congr 1
  apply QMat.ext
  rintro ⟨i,j⟩ ⟨⟩
  rw [col_probeVec, QMat.mul_apply_fintype]
  fin_cases j <;> simp [QMat.adj_apply, QMat.select_apply, apply_ite star]

lemma axis (h : Coherent g) (p q : I → UQuat) (i) (z : BVec) :
    (g p).quad (probeVec (QMat.unitCol i) z) =
      (g q).quad (probeVec (QMat.unitCol i) z) :=
  h.single_phase p q i _ fun j hj => by
    by_contra ne
    simp [probeVec, QMat.unitCol_apply, ne] at hj

lemma zero_of_phase (h : Coherent g) (nonpos : g ≤ 0) {p} (hp : g p = 0) : g = 0 := by
  funext q
  apply Form.pd_one.eq_of_le_of_dot (nonpos q)
  rw [h.trace q p, hp, Pi.zero_apply]

end Plane.Coherent
end OAI.NumberTheory.BSD.RADCOM.C11
