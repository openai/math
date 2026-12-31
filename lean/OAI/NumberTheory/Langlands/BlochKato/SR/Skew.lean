module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRWindow

/-!
# Transverse precision geometry

Normalized precision Q moves off diagonally. Chords of the transverse
subspace stay in it by the reflection description.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Skew

open Probability.Langlands

open _root_.Matrix Matrix Ink
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Slice (ι : Type) := MainCov ι

def door : Cov.Frame (PairIx ι) :=
  (1 : Cov.Frame ι).prod (-1 : Cov.Frame ι)

lemma door_val :
    (door (ι := ι) : Mat (PairIx ι)) = fromBlocks 1 0 0 (-1) := rfl

lemma fix_one : door (ι := ι) • (1 : Slice ι) = 1 := by
  apply Cov.Point.ext
  rw [Cov.Point.val_smul, door_val, Cov.Point.val_one, Matrix.mul_one,
    fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [fromBlocks_one]

def Open (Q : Slice ι) : Prop := door (ι := ι) • Q = Q⁻¹

lemma open_one : Open (1 : Slice ι) := by rw [Open,fix_one,Cov.inv_one_point]

lemma Open.line {P Q : Slice ι} (h : Open P) (k : Open Q) (t) : Open (Cov.line P Q t) := by
  rw [Open, ← Cov.line_smul, h, k, Cov.line_inv]

lemma Open.pow {Q : Slice ι} (h : Open Q) (t) : Open (Cov.pow Q t) := by
  rw [← Cov.one_line]
  exact open_one.line h t

lemma open_iff (Q : Slice ι) :
    Open Q ↔ (Cov.log Q).val.toBlocks₁₁ = 0 ∧ (Cov.log Q).val.toBlocks₂₂ = 0 := by
  rw [Open, ← Cov.log_injective.eq_iff, ← Herm.val_injective.eq_iff,
    Cov.log_of_fix_one Q fix_one, Cov.log_inv, Herm.val_neg, door_val]
  generalize (Cov.log Q).val = A
  rw [← fromBlocks_toBlocks A, fromBlocks_multiply, fromBlocks_conjTranspose,
    fromBlocks_multiply, fromBlocks_neg]
  simp
  have h (B : Mat ι) : B = -B ↔ B = 0 := by
    constructor
    · intro g; ext i j
      exact self_eq_neg.mp (congrArg (fun m => m i j) g)
    · rintro rfl; simp
  rw [h,h]

def normFactor (ι : Type) [Fintype ι] : ℝ := √((Fintype.card ι : ℝ)/2)

/-- Frobenius coordinates, scaled to give Euclidean tangent metric. -/
def J : Mat ι →ₗ[ℝ] Herm (PairIx ι) where
  toFun Z := normFactor ι • Herm.mk (fromBlocks 0 Z Zᴴ 0) (by simp [IsHermitian, fromBlocks_conjTranspose])
  map_add' := by
    intros
    rw [← smul_add]
    exact congrArg _ (Herm.ext (by simp [fromBlocks_add]))
  map_smul' := by
    intro r x
    rw [RingHom.id_apply, smul_comm r]
    exact congrArg _ (Herm.ext (by simp [fromBlocks_smul]))

omit [DecidableEq ι] in
lemma J_val (Z : Mat ι) : (J Z).val = normFactor ι • fromBlocks 0 Z Zᴴ 0 := rfl

lemma J_sq (Z : Mat ι) :
    ‖J Z‖^2 = Fintype.card ι * ‖Z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Herm.inner_eq_trace,
    J_val, real_inner_eq_re_trace, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    normFactor, Real.sq_sqrt (by positivity), fromBlocks_multiply, trace_smul]
  have tr (A B C D : Mat ι) : (fromBlocks A B C D).trace = A.trace + D.trace := by
    simp [trace, Fintype.sum_sum_type]
  simp [tr, trace_mul_comm Z]
  ring

def point (Z : Mat ι) : Slice ι := Cov.exp (J Z)

lemma open_point (Z : Mat ι) : Open (point Z) := by
  rw [open_iff, point, Cov.log_exp, J_val, fromBlocks_smul]
  simp

lemma point_zero : point (0 : Mat ι) = 1 := by rw [point, map_zero, Cov.exp_zero]

lemma point_smul (Z : Mat ι) (t : ℝ) :
    point (t • Z) = Cov.pow (point Z) t := by
  rw [Cov.pow, point, point, Cov.log_exp, map_smul]

def remnant (Q : Cov.Point ι) : Mat ι :=
  Q.val - (2 : ℝ) • (Cov.log Q).val

lemma remnant_eq (F : Cov.Frame ι) (fix : F • (1 : Cov.Point ι) = 1)
    (x : ι → ℝ) :
    remnant (F • Cov.diag x) = (F : Mat ι) *
      diagonal (fun i => ((Real.exp (2*x i) - 2*x i : ℝ) : ℂ)) * (F : Mat ι)ᴴ := by
  rw [remnant,Cov.log_of_fix_one _ fix,Cov.Point.val_smul,Cov.log_diag,Cov.val_diag,
    Herm.val_diag, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

lemma one_eq (F : Cov.Frame ι) (fix : F • (1 : Cov.Point ι) = 1) (r : ℝ) :
    r • (1 : Mat ι) = (F : Mat ι) * diagonal (fun _ => (r : ℂ)) * (F : Mat ι)ᴴ := by
  rw [← Cov.Point.val_one, ← fix, Cov.Point.val_smul, Cov.Point.val_one,
    ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h]

lemma remnant_lower (Q : Cov.Point ι) : (remnant Q - 1).PosSemidef := by
  obtain ⟨F,x,fix,rfl⟩ := Cov.spectral Q
  rw [remnant_eq F fix, ← one_smul ℝ (1 : Mat ι), one_eq F fix,
    ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro i
  rw [sub_nonneg, Complex.real_le_real]
  linarith [Real.add_one_le_exp (2*x i)]

lemma remnant_upper (Q : Cov.Point ι) {r : ℝ} (hr : ‖Cov.log Q‖^2 ≤ r)
    (small : r ≤ 1/4) :
    (Real.exp (4*r) • 1 - remnant Q).PosSemidef := by
  obtain ⟨F,x,fix,rfl⟩ := Cov.spectral Q
  rw [remnant_eq F fix, one_eq F fix, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  apply PosSemidef.mul_mul_conjTranspose_same
  rw [posSemidef_diagonal_iff]
  intro i
  rw [sub_nonneg, Complex.real_le_real]
  rw [Cov.norm_log_of_fix_one _ fix, ← Cov.dist_one, ← Cov.diag_zero, Cov.dist_diag_sq] at hr
  simp only [Pi.zero_apply, sub_zero] at hr
  have h : x i ^ 2 ≤ r :=
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hr
  have g : |2*x i| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le g)).2, Real.add_one_le_exp (4*r)]

end OAI.NumberTheory.Langlands.BlochKato.SR.Skew
