module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Multi
public import OAI.NumberTheory.BSD.C12.QBasisMore

public noncomputable section
open scoped Quaternion RealInnerProductSpace
open OAI.NumberTheory.BSD.C11

namespace OAI.NumberTheory.BSD.C12

structure ProjectForm (a : ℕ) where
  h : Multi a →ₗ[ℝ] Multi a →ₗ[ℝ] ℍ
  herm (x y) : star (h x y) = h y x
  rot (x y i) : h (x ⬝ᵣ qb i) (y ⬝ᵣ qb i) = h x y
  re (x y) : (h x y).re = ⟪x,y⟫

namespace ProjectForm

variable {a : ℕ} (f : ProjectForm a)

theorem adjoint (x y : Multi a) (q : ℍ) :
    f.h (x ⬝ᵣ q) y = f.h x (y ⬝ᵣ star q) := by
  rw [← Multi.action_apply, ← Multi.action_apply, ← qb.sum_repr' q]
  simp only [star_sum, Quaternion.star_smul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Multi.action_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← f.rot x (y ⬝ᵣ star (qb i)) i, Multi.rsmul_rsmul,
    star_qb_mul_qb, Multi.rsmul_one]

lemma complete (L : ℍ →ₗ[ℝ] ℍ) (q : ℍ) :
    ∑ i, L (qb i * q) * qb i = (∑ i, L (qb i) * qb i) * star q := by
  calc
    _ = ∑ i, ∑ j, L (qb j) * (⟪qb i, qb j * star q⟫ • qb i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← qb.sum_repr' (qb i * q), map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_mul_assoc, mul_smul_comm, real_inner_comm, qinner_mul_right]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, qb.sum_repr', mul_assoc]

def K (x y : Multi a) : ℍ := ∑ i, f.h x (y ⬝ᵣ qb i) * qb i

/-- The projected real pairing. -/
def B (x y : Multi a) : ℝ := 4 * (f.K x y).re

lemma coe_four : ((4:ℝ) : ℍ) = 4 := Quaternion.coe_natCast 4

theorem pair (x y : Multi a) (s t : ℍ) :
    ∑ i, ∑ j, star (qb i) * f.h (x ⬝ᵣ qb i ⬝ᵣ s) (y ⬝ᵣ qb j ⬝ᵣ t) * qb j =
      ↑(f.B x y) * s * star t := by
  have h (q : ℍ) : ∑ j, f.h x (y ⬝ᵣ (qb j * q)) * qb j = f.K x y * star q :=
    complete ((f.h x).comp (Multi.action y)) q
  rw [B, Quaternion.coe_mul, coe_four, ← qb_sum_conj, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Multi.rsmul_rsmul, f.adjoint, mul_assoc, ← Finset.mul_sum]
  rw [h, star_mul t, star_star]
  simp only [mul_assoc]


theorem B_symm (x y : Multi a) : f.B x y = f.B y x := by
  have p (u v : Multi a) := f.pair u v 1 1
  simp only [star_one, mul_one, Multi.rsmul_one] at p
  apply Quaternion.coe_injective
  rw [← Quaternion.star_coe, ← p, ← p, star_sum, Finset.sum_comm (f := fun i j =>
    star (qb i) * f.h (y ⬝ᵣ qb i) (x ⬝ᵣ qb j) * qb j)]
  simp only [star_sum, star_mul, star_star, f.herm, mul_assoc]

theorem B_add (x y z : Multi a) : f.B (x+y) z = f.B x z + f.B y z := by
  simp only [B, K, map_add, LinearMap.add_apply, add_mul, Finset.sum_add_distrib,
    Quaternion.re_add, mul_add]

theorem B_smul (c : ℝ) (x y : Multi a) : f.B (c • x) y = c * f.B x y := by
  simp only [B, K, map_smul, LinearMap.smul_apply, smul_mul_assoc,
    ← Finset.smul_sum, Quaternion.re_smul, smul_eq_mul]
  ring

lemma K_trace (x y : Multi a) :
    ∑ i, f.K (x ⬝ᵣ qb i) (y ⬝ᵣ qb i) = (4:ℝ) • f.h x y := by
  simp only [K, f.adjoint, Multi.rsmul_rsmul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, ← Multi.action_apply,
    qb_sum_conj', ← coe_four, ← Quaternion.coe_mul]
  simp only [Multi.action_apply, Multi.rsmul_real, map_smul]
  rw [Fin.sum_univ_four]
  simp [qb_zero, qb_one, qb_two, qb_three]

theorem trace (x y : Multi a) :
    ∑ i, f.B (x ⬝ᵣ qb i) (y ⬝ᵣ qb i) = 16 * ⟪x,y⟫ := by
  unfold B
  rw [← Finset.mul_sum, ← qre_sum, f.K_trace, Quaternion.re_smul,
    f.re, smul_eq_mul]
  ring


/-- Extend a short list by one `B`-orthonormal vector. -/
theorem extend {n : ℕ} (hn : n < a) (u : Fin n → Multi a) :
    ∃ x, f.B x x = 1 ∧ ∀ j, f.B x (u j) = 0 := by
  let L : Multi a →ₗ[ℝ] (Fin 4 × Fin n → ℝ) :=
    { toFun := fun x ij => f.B (x ⬝ᵣ qb ij.1) (u ij.2)
      map_add' := by
        intro x y; ext ij; simp [Multi.add_rsmul, f.B_add]
      map_smul' := by
        intro c x; ext ij; simp [Multi.smul_rsmul, f.B_smul] }
  have h : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [Module.finrank_pi_fintype, Multi.finrank]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, hi⟩ : ∃ i, 0 < f.B (x ⬝ᵣ qb i) (x ⬝ᵣ qb i) := by
    by_contra! h
    apply not_le_of_gt (mul_pos (by norm_num : (0:ℝ) < 16) (real_inner_self_pos.mpr hx0))
    rw [← f.trace]
    exact Finset.sum_nonpos fun i _ => h i
  let y := x ⬝ᵣ qb i
  refine ⟨(Real.sqrt (f.B y y))⁻¹ • y, ?_, ?_⟩
  · rw [f.B_smul, f.B_symm y (_ • y), f.B_smul, ← mul_assoc, ← pow_two, inv_pow,
      Real.sq_sqrt hi.le, inv_mul_cancel₀ hi.ne']
  · intro j
    rw [f.B_smul, show f.B y (u j) = 0 from congrFun hx (i,j), mul_zero]

theorem frame {n : ℕ} (hn : n ≤ a) :
    ∃ u : Fin n → Multi a, ∀ i j, f.B (u i) (u j) = if i = j then 1 else 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (by omega)
    obtain ⟨x, hx, hxu⟩ := f.extend hn u
    refine ⟨Fin.cons x u, ?_⟩
    have hux (j) : f.B (u j) x = 0 := (f.B_symm _ _).trans (hxu j)
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [hx, hxu, hux, hu]
    exact Ne.symm (Fin.succ_ne_zero _)

/-- Aligned directions for the two quaternion actions. -/
theorem project :
    ∃ u : Fin a → Multi a, ∀ i j s t,
      ∑ r, ∑ p, star (qb r) * f.h (u i ⬝ᵣ qb r ⬝ᵣ s) (u j ⬝ᵣ qb p ⬝ᵣ t) * qb p
        = if i = j then s * star t else 0 := by
  obtain ⟨u,hu⟩ := f.frame (le_refl a)
  refine ⟨u, fun i j s t => ?_⟩
  rw [f.pair, hu]
  split <;> simp

end ProjectForm
end OAI.NumberTheory.BSD.C12
