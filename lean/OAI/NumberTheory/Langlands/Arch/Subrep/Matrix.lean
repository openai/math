module

public import OAI.NumberTheory.Langlands.Arch.Subrep.ArchIndAPI
public import OAI.NumberTheory.Langlands.MGL.Unitary
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Lie algebra Iwasawa tools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

attribute [local instance 100] LieRing.ofAssociativeRing

lemma exp_skew {X : Mat n K} (hX : Xᴴ = -X) (t : ℝ) :
    LieAlg.exp (t • lie X) ∈ MGL.maxK n K := by
  rw [MGL.mem_maxK_iff_unitary', ← LieAlg.exp_neg, LieAlg.exp_units, LieAlg.exp_units,
    ← exp_conjTranspose]
  simp [lie, hX]

variable {π}

lemma D_skew {W : Submodule ℂ π.Smooth} (hw : W.FG) (hs : Stable π W)
    {X} (hX : Xᴴ = -X) {v} (hv : v ∈ W) : D π X v ∈ W := by
  let T := W.map π.sVal.toLinearMap
  have : FiniteDimensional ℂ T := Module.Finite.iff_fg.mpr (hw.map _)
  have hh (t : ℝ) : π.ρ (LieAlg.exp (t • lie X)) v ∈ T :=
    ⟨_, hs _ (exp_skew hX t) v hv, rfl⟩
  have hd : π.sVal (D π X v) ∈ T :=
    T.closed_of_finiteDimensional.mem_of_tendsto (π.hasDerivAt_dρ (lie X) v).tendsto_slope_zero
      (Filter.Eventually.of_forall (fun _ ↦ T.smul_of_tower_mem _ (T.sub_mem (hh _) (hh _))))
  obtain ⟨w,hw',he⟩ := hd
  exact (show w = D π X v from HilbRep.Smooth.ext he) ▸ hw'

lemma inner_D (hu : π.Unitary) (X) (w v : π.Smooth) :
    ⟪(w : π), (D π X v : π)⟫_ℂ = -⟪(D π X w : π), (v : π)⟫_ℂ := by
  have hd := HasDerivAt.inner ℂ (π.hasDerivAt_dρ (lie X) w) (π.hasDerivAt_dρ (lie X) v)
  simp only [hu.inner, zero_smul, LieAlg.exp_zero, map_one,
    one_apply_eq_self] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

omit [LocalFld K] [IsArch K] in
lemma single_H (i : Fin n) :
    single i i (1 : K) = H i ∨ ∃ j, single i i (1 : K) = H i - H j := by
  by_cases hi : i.val + 1 < n
  · right; refine ⟨⟨_,hi⟩, ?_⟩
    ext a b
    simp only [single, of_apply, Matrix.sub_apply, H, diagonal_apply]
    simp only [show (⟨_,hi⟩ : Fin n) ≤ a ↔ i.val + 1 ≤ a.val from Iff.rfl]
    split_ifs <;> first | omega | simp
  · left
    ext a b
    simp only [single, of_apply, H, diagonal_apply]
    split_ifs <;> first | rfl | omega

omit [LocalFld K] [IsArch K] in
lemma iwasawa (W : Submodule ℝ (Mat n K)) (hh : ∀ i, H i ∈ W)
    (hr : ∀ i j, j < i → ∀ x, single i j x ∈ W)
    (hk : ∀ X, Xᴴ = -X → X ∈ W) (X) : X ∈ W := by
  rw [matrix_eq_sum_single X]
  refine W.sum_mem (fun i _ ↦ W.sum_mem (fun j _ ↦ ?_))
  generalize X i j = x
  rcases lt_trichotomy j i with h | rfl | h
  · exact hr _ _ h x
  · have he : single j j (1 : K) ∈ W := by
      rcases single_H (K := K) j with he|⟨k,he⟩
      · rw [he]; exact hh _
      · rw [he]; exact W.sub_mem (hh _) (hh _)
    rw [← sub_add_cancel (single j j x) (RCLike.re x • single j j 1)]
    refine W.add_mem (hk _ ?_) (W.smul_mem _ he)
    rw [conjTranspose_sub, conjTranspose_single, conjTranspose_smul, conjTranspose_single]
    ext a b
    simp [single, RCLike.real_smul_eq_coe_mul]
    split
    · linear_combination RCLike.add_conj x
    · rfl
  · rw [← sub_add_cancel (single i j x) ((single i j x)ᴴ)]
    refine W.add_mem (hk _ (by simp)) ?_
    rw [conjTranspose_single]
    exact hr _ _ h _

section
omit [LocalFld K] [IsArch K]

lemma a_zero : (a 0 : MGL n K) = 1 := by simp [a]

lemma a_add (t s : ℝ) : (a (t + s) : MGL n K) = a t * a s :=
  LieAlg.exp_add_smul _ _ _

lemma a_neg (t : ℝ) : (a (-t) : MGL n K) = (a t)⁻¹ := by simp [a]

lemma h_diag : (h : Mat n K) = diagonal (fun i ↦ -(i.val + 1 : K)) := by
  ext i j
  simp only [h, Matrix.neg_apply, Matrix.sum_apply, H, diagonal_apply]
  by_cases he : i = j
  · simp only [ite_eq_left he, ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ≤ i) = Finset.Iic i by ext; simp]
    simp
  · simp [he]

lemma exp_diag (d : Fin n → ℝ) :
    NormedSpace.exp (diagonal fun i ↦ (d i : K)) =
    diagonal (fun i ↦ (Real.exp (d i) : K)) := by
  rw [Matrix.exp_diagonal, Real.exp_eq_exp_ℝ]
  congr 1
  funext i
  exact (NormedSpace.map_exp (Pi.evalRingHom _ i) (continuous_apply i)
    (fun j ↦ (d j : K))).trans (NormedSpace.map_exp (algebraMap ℝ K)
      RCLike.continuous_ofReal (d i)).symm

lemma a_val (t : ℝ) :
    (a t : MGL n K).val = diagonal (fun i ↦ (Real.exp (t * -(i.val + 1 : ℝ)) : K)) := by
  rw [a, LieAlg.exp_units, map_smul, lie, LieEquiv.apply_symm_apply, h_diag,
    ← diagonal_smul, ← exp_diag]
  congr 2
  funext i
  simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, RCLike.ofReal_neg,
    RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_natCast]

/-- Root scaling. -/
def wave (i j : Fin n) (t : ℝ) : ℝ :=
  Real.exp ((j.val - (i.val : ℝ)) * t)

lemma a_root (i j : Fin n) (x : K) (t) :
    (a t).val * single i j x * (a t)⁻¹.val = wave i j t • single i j x := by
  rw [← a_neg, a_val, a_val]
  ext k l
  simp only [mul_diagonal, diagonal_mul, Matrix.smul_apply, single, of_apply]
  split
  · rename_i he; rcases he with ⟨rfl,rfl⟩
    rw [mul_right_comm, ← RCLike.ofReal_mul, ← Real.exp_add, wave, RCLike.real_smul_eq_coe_mul]
    ring_nf
  · simp

lemma wave_pos (i j : Fin n) (t) : 0 < wave i j t := Real.exp_pos _

lemma wave_le {i j : Fin n} (hji : j < i) {t : ℝ} (ht : 0 ≤ t) :
    wave i j t ≤ Real.exp (-t) := by
  apply Real.exp_le_exp.mpr
  have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hji
  nlinarith

lemma wave_swap (i j : Fin n) (t) : wave j i t * wave i j t = 1 := by
  rw [wave, wave, ← Real.exp_add]; ring_nf; simp

end

/-! ## Radial coefficients -/

variable (π)

/-- The same as `coeff`, bundled on the right. -/
def c (w : π.Smooth) (t : ℝ) : π.Smooth →L[ℂ] ℂ :=
  (innerSL ℂ (π.sVal w)).comp ((π.ρ (a t)).comp π.sVal)

lemma c_def (w : π.Smooth) (t : ℝ) (v : π.Smooth) :
    c π w t v = ⟪π.sVal w, π.ρ (a t) v⟫_ℂ := rfl

lemma c_sub (w w' : π.Smooth) (t v) :
    c π (w - w') t v = c π w t v - c π w' t v := by
  simp [c_def, inner_sub_left]

lemma hasDeriv_c (w v t) :
    HasDerivAt (fun s ↦ c π w s v) (c π w t (D π h v)) t :=
  ((innerSL ℂ (π.sVal w)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (π.hasDerivAt_exp_smul (lie h) v t)

variable {π}

lemma c_root (hu : π.Unitary) (w t i j x v) :
    c π w t (D π (single i j x) v) =
      -wave i j t * c π (D π (single i j x) w) t v := by
  change ⟪(w : π), π.sVal (π.sρ (a t) _)⟫_ℂ = _
  rw [sρ_D, a_root, map_smul, _root_.smul_apply]
  rw [← Complex.coe_smul, map_smul, inner_smul_right]
  rw [neg_mul, ← mul_neg]
  exact congrArg (_ * ·) (inner_D hu _ w _)

end OAI.NumberTheory.Langlands.Arch.Subrep
