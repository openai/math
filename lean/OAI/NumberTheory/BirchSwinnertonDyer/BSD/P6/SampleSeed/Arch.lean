module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Class

/-!
# Archimedean volume at a positive sample

Volume from a full array of simultaneous symbols. In classical frames
this is just the absolute determinant of the real matrix of the symbols.
In Betti coordinates one puts in the factor for the determinant weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P4
open scoped _root_.Matrix ComplexConjugate

variable (Y : SampleSeed) (n : ℕ) (ms : Y.coeff.ι → Symbol (Y.obj n))

/-- Betti-coordinate matrix of archimedean symbol columns. -/
def archMatrix : Matrix Y.coeff.ι Y.coeff.ι ℂ :=
  Matrix.of fun i j => (ms j).arch i

/-- The volume in the sample formula. -/
def period : ℝ :=
  ‖(Y.archMatrix n ms).det * (2 * Real.pi * Complex.I) ^ Y.w n‖

lemma period_nonneg : 0 ≤ Y.period n ms := norm_nonneg _

lemma period_ne_zero_iff : Y.period n ms ≠ 0 ↔ (Y.archMatrix n ms).det ≠ 0 := by
  simp [period, Real.pi_ne_zero]

lemma archMatrix_smul (d : Y.coeff.ι → ℚ) :
    Y.archMatrix n (fun i => d i • ms i) =
      Y.archMatrix n ms * Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext j i
  simp [archMatrix, Rat.smul_def, mul_comm]

lemma period_smul (d : Y.coeff.ι → ℚ) :
    Y.period n (fun i => d i • ms i) = Y.period n ms * |((∏ i, d i : ℚ) : ℝ)| := by
  rw [period, archMatrix_smul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    norm_mul, ← Rat.cast_prod, Complex.norm_ratCast, period]

private lemma real_coeff {ι : Type} [Fintype ι] [DecidableEq ι]
    {κ : Type} (C : Matrix ι ι ℂ) (A : Matrix ι κ ℂ) (B : Matrix ι ι ℂ)
    (ha : C * A = A.map conj) (hb : C * B = B.map conj)
    (h : IsUnit B.det) :
    ∃ M : Matrix ι κ ℝ, B * M.map Complex.ofRealHom = A := by
  let X := B⁻¹ * A
  have bx : B * X = A := by unfold X; rw [← Matrix.mul_assoc, B.mul_nonsing_inv h, Matrix.one_mul]
  have e : B.map conj * X.map conj = B.map conj * X := by
    rw [← Matrix.map_mul, bx, ← ha, ← hb, Matrix.mul_assoc, bx]
  have e' := congrArg ((B⁻¹).map conj * ·) e
  simp only [← Matrix.mul_assoc] at e'
  rw [← Matrix.map_mul, B.nonsing_inv_mul h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.one_mul] at e'
  refine ⟨X.map Complex.re, Eq.trans ?_ bx⟩
  congr 1
  ext i j
  exact Complex.conj_eq_iff_re.mp (congrArg (fun M => M i j) e')

variable {κ : Type}

/-- Real coefficient combination of the archimedean frame. -/
def archPaint : (Y.coeff.ι → ℝ) →ₗ[ℝ] (Y.obj n).ι → ℂ where
  toFun t := ∑ j, t j • (Y.bc n).col j
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

def Renders (ms : κ → Symbol (Y.obj n)) (M : Matrix Y.coeff.ι κ ℝ) : Prop :=
  ∀ i, (ms i).arch = Y.archPaint n (M.col i)

private lemma archPaint_entry (M : Matrix Y.coeff.ι κ ℝ) (i : κ) (k : Y.coeff.ι) :
    Y.archPaint n (M.col i) k = (Y.bc n * M.map Complex.ofRealHom) k i := by
  rw [archPaint, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Matrix.mul_apply]
  simp only [Pi.smul_apply, Complex.real_smul, Matrix.map_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

theorem renders (ms : κ → Symbol (Y.obj n))
    (hm : ∀ i, (Y.obj n).conj.castInt ℂ *ᵥ (ms i).arch = star (ms i).arch) :
    ∃ M : Matrix Y.coeff.ι κ ℝ, Y.Renders n ms M := by
  have hu : IsUnit (Y.bc n).det := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro e
    simpa [e] using Y.bc_norm n
  obtain ⟨M, h⟩ := real_coeff ((Y.obj n).conj.castInt ℂ)
    (Matrix.of fun j i => (ms i).arch j) (Y.bc n)
    (Matrix.ext (fun _ i => congrFun (hm i) _))
    (Matrix.ext (fun _ i => congrFun (Y.bc_real n i) _)) hu
  refine ⟨M, fun i => ?_⟩
  funext k
  rw [archPaint_entry, h]
  rfl

theorem period_li (hd : Y.period n ms ≠ 0) :
    LinearIndependent ℝ (fun i => (ms i).arch) := by
  apply LinearIndependent.restrict_scalars (K := ℂ) (by simp [Function.Injective, Complex.real_smul])
  exact Matrix.linearIndependent_cols_of_det_ne_zero ((period_ne_zero_iff ..).mp hd)

variable {Y n ms}

theorem Renders.period {M : Matrix Y.coeff.ι Y.coeff.ι ℝ} (h : Y.Renders n ms M) :
    |M.det| = Y.period n ms := by
  have e : Y.archMatrix n ms = Y.bc n * M.map Complex.ofRealHom := Matrix.ext fun k i =>
    (congrFun (h i) k).trans (archPaint_entry ..)
  have hd : (M.map Complex.ofRealHom).det = M.det := (Complex.ofRealHom.map_det M).symm
  rw [SampleSeed.period, e, Matrix.det_mul, hd, mul_right_comm, norm_mul, bc_norm, one_mul,
    Complex.norm_real]
  rfl

theorem Renders.li {xs : κ → Symbol (Y.obj n)} {M : Matrix Y.coeff.ι κ ℝ}
    (h : Y.Renders n xs M) (ha : LinearIndependent ℝ (fun i => (xs i).arch)) :
    LinearIndependent ℝ M.col :=
  LinearIndependent.of_comp (Y.archPaint n)
    (show LinearIndependent ℝ (fun i => Y.archPaint n (M.col i)) from funext h ▸ ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
