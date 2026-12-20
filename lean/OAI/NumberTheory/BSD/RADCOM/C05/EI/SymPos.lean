module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order

/-!
# Order and norm on real symmetric matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy.SymMat
open Matrix
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem isHermitian (A : SymMat ι) : A.mat.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mat]

theorem posSemidef_iff (A : SymMat ι) : A.mat.PosSemidef ↔ 0 ≤ A := by
  simp only [posSemidef_iff_dotProduct_mulVec, A.isHermitian, true_and, star_trivial,
    nonneg_iff, ev_eq]

theorem posDef_iff (A : SymMat ι) : A.mat.PosDef ↔ A.PD := by
  simp only [posDef_iff_dotProduct_mulVec, A.isHermitian, true_and, star_trivial, PD, ev_eq]

open scoped MatrixOrder in
theorem exists_gram {A : SymMat ι} (h : 0 ≤ A) :
    ∃ M : Matrix ι ι ℝ, A.mat = Mᵀ * M := by
  classical
  obtain ⟨M, hM⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((A.posSemidef_iff.mpr h).nonneg)
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hM
  exact ⟨M, hM⟩

/-- Every positive test is a sum of squares, one per coordinate. -/
theorem exists_sum_sq {A : SymMat ι} (h : 0 ≤ A) :
    ∃ x : ι → ι → ℝ, A = ∑ i, sq (x i) := by
  obtain ⟨M, hM⟩ := exists_gram h
  use fun i => M i
  apply mat_injective
  rw [hM, mat_sum]
  ext i j
  simp only [mul_apply, transpose_apply, Matrix.sum_apply, mat_sq, vecMulVec_apply]

theorem dot_nonneg {A B : SymMat ι} (h : 0 ≤ A) (h' : 0 ≤ B) : 0 ≤ A.dot B := by
  obtain ⟨x, rfl⟩ := exists_sum_sq h'
  rw [map_sum]
  exact Finset.sum_nonneg fun _ _ => by rw [dot_sq]; exact nonneg_iff.mp h _

theorem monotone_dot {A : SymMat ι} (h : 0 ≤ A) : Monotone (A.dot) :=
  fun _ _ h' => sub_nonneg.mp (by rw [← map_sub]; exact dot_nonneg h (sub_nonneg.mpr h'))

end OAI.NumberTheory.BSD.RADCOM.Energy.SymMat

namespace OAI.NumberTheory.BSD.RADCOM.Energy

theorem bilinearCS {M : Type*} [AddCommGroup M] [Module ℝ M]
    (d : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (sym : ∀ x y, d x y = d y x) (nn : ∀ x, 0 ≤ d x x)
    (x y : M) : d x y ^ 2 ≤ d x x * d y y := by
  have h : discrim (d x x) (2 * d x y) (d y y) ≤ 0 := by
    apply discrim_le_zero
    intro t
    apply (nn (t • x + y)).trans
    apply le_of_eq
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, sym y x]
    ring
  unfold discrim at h
  linarith only [h]

namespace SymMat
open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

theorem ev_sq_le {A : SymMat ι} (h : 0 ≤ A) (x y : ι → ℝ) :
    A.ev x y ^ 2 ≤ A.ev x x * A.ev y y :=
  bilinearCS A.ev A.ev_comm (nonneg_iff.mp h) x y

theorem dot_entries (A B : SymMat ι) :
    A.dot B = ∑ i, ∑ j, A.mat i j * B.mat i j := by
  conv_lhs => rw [dot_eq, ← B.transpose_mat]
  simp only [trace, diag_apply, mul_apply, transpose_apply]

theorem dot_self (A : SymMat ι) : A.dot A = ‖A‖ ^ 2 := by
  rw [dot_entries, ← norm_mat, frobenius_norm_def]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  rw [Real.sq_sqrt (by positivity)]
  simp only [pow_two]

theorem abs_dot_le (A B : SymMat ι) : |A.dot B| ≤ ‖A‖ * ‖B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, ← dot_self, ← dot_self]
  exact bilinearCS dot dot_comm (fun x => by rw [dot_self]; positivity) A B

theorem norm_sq (x : ι → ℝ) : ‖sq x‖ = x ⬝ᵥ x := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ x ⬝ᵥ x from
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mp
  rw [← dot_self, dot_sq, ev_sq, pow_two]

theorem le_norm_one [DecidableEq ι] (A : SymMat ι) :
    A ≤ ‖A‖ • (1 : SymMat ι) := by
  rw [le_iff]
  intro x
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ev_one, ← dot_sq, ← norm_sq]
  exact (le_abs_self _).trans (abs_dot_le _ _)

theorem norm_le_dot_one [DecidableEq ι] {A : SymMat ι} (h : 0 ≤ A) :
    ‖A‖ ≤ A.dot 1 := by
  obtain ⟨x, rfl⟩ := exists_sum_sq h
  rw [dot_comm, map_sum]
  simpa only [norm_sq, dot_sq, ev_one] using
    norm_sum_le Finset.univ (fun i => sq (x i))

theorem norm_le_of_sandwich {A B : SymMat ι} (l : -B ≤ A) (u : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← dot_self, ← dot_self]
  have h := dot_nonneg (sub_nonneg.mpr u) (neg_le_iff_add_nonneg'.mp l)
  rw [map_add, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, dot_comm A B] at h
  linarith only [h]

theorem norm_mono {A B : SymMat ι} (h : 0 ≤ A) (h' : A ≤ B) : ‖A‖ ≤ ‖B‖ :=
  norm_le_of_sandwich ((neg_nonpos.mpr (h.trans h')).trans h) h'

instance : CompactIccSpace (SymMat ι) where
  isCompact_Icc {A B} :=
    (isCompact_closedBall A ‖B-A‖).of_isClosed_subset isClosed_Icc
      fun X h => Metric.mem_closedBall.mpr <| by
        rw [dist_eq_norm]
        exact norm_mono (sub_nonneg.mpr h.1) (sub_le_sub h.2 le_rfl)

theorem PD.smul {A : SymMat ι} (h : A.PD) {c : ℝ} (hc : 0 < c) : (c • A).PD :=
  fun x hx => by
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    exact mul_pos hc (h x hx)

theorem PD.add {A B : SymMat ι} (h : A.PD) (h' : 0 ≤ B) : (A+B).PD :=
  h.mono (le_add_of_nonneg_right h')

theorem PD.dot_pos {A B : SymMat ι} (h : A.PD) (hb : 0 < B) : 0 < A.dot B := by
  obtain ⟨x, rfl⟩ := exists_sum_sq hb.le
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! hzero
    simp [hzero, sq] at hb
  obtain ⟨i, hi⟩ := hex
  rw [map_sum]
  exact Finset.sum_pos' (fun _ _ => dot_nonneg h.nonneg (sq_nonneg _))
    ⟨i, Finset.mem_univ i, by rw [dot_sq]; exact h _ hi⟩

theorem PD.boundary [DecidableEq ι] {A : SymMat ι} (h : A.PD) :
    ∃ ε : ℝ, 0 < ε ∧ ε • (1 : SymMat ι) ≤ A := by
  have hc : IsCompact (Metric.sphere (0 : SymMat ι) 1 ∩ Set.Ici 0) :=
    (isCompact_sphere _ _).inter_right isClosed_Ici
  obtain ⟨ε, hε, b⟩ :=
    hc.exists_forall_le' A.dot.continuous_of_finiteDimensional.continuousOn
      (a := 0) fun X hX =>
        h.dot_pos (lt_of_le_of_ne hX.2 (by
          rintro rfl; simpa using (show (0 : SymMat ι) ∈ Metric.sphere 0 1 from hX.1)))
  refine ⟨ε, hε, le_iff.mpr fun x => ?_⟩
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ev_one, ← dot_sq,
    ← norm_sq, smul_eq_mul]
  by_cases hx : sq x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have t := b (‖sq x‖⁻¹ • sq x)
    ⟨by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
    , smul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg x)⟩
  rwa [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hp] at t

theorem abs_entry_le (A : SymMat ι) (i j : ι) : |A.mat i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, ← dot_self, dot_entries, pow_two]
  exact (Finset.single_le_sum (f := fun k => A.mat i k * A.mat i k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans <|
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)

@[fun_prop]
theorem continuous_mat : Continuous (mat (ι := ι)) :=
  matL.continuous_of_finiteDimensional

end SymMat
end OAI.NumberTheory.BSD.RADCOM.Energy
