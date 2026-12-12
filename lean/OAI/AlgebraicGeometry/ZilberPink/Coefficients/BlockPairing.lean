module

public import OAI.Analysis.MatrixNorm.BlockDiagonal
public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
import all OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryFiltration
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Direct sums of polarized flags
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace BlockForm

open OAI.NumberTheory.Transcendence.Schanuel Groups OAI.NumberTheory.Transcendence.IteratedPeriods
open scoped Kronecker ComplexConjugate

variable {I n : Type} [DecidableEq I]

lemma transpose (A : I → Matrix n n ℂ) :
    (OAI.Analysis.MatrixNorm.rowBlockDiagonal A)ᵀ = OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => (A i)ᵀ) := by
  simp only [OAI.Analysis.MatrixNorm.rowBlockDiagonal, reindex_apply, transpose_submatrix, blockDiagonal_transpose]

lemma star (A : I → Matrix n n ℂ) :
    (OAI.Analysis.MatrixNorm.rowBlockDiagonal A)ᴴ = OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => (A i)ᴴ) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j
  · subst j; simp
  · simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, h, Ne.symm h]

lemma smul (c : ℂ) (A : I → Matrix n n ℂ) :
    OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => c • A i) = c • OAI.Analysis.MatrixNorm.rowBlockDiagonal A := by
  ext; simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]

variable [DecidableEq n]

lemma std (d : I → n → ℤ) :
    OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => standardPairingMatrix (d i)) = standardPairingMatrix (Function.uncurry d) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, OAI.NumberTheory.Transcendence.IteratedPeriods.standardPairingMatrix, diagonal_apply, ite_and]

variable [Fintype I] [Fintype n]

lemma val (A : I → GL n ℂ) :
    (ComplexGL.block A).val = OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun i => (A i).val) := rfl

lemma conj_block (A : I → GL n ℂ) :
    GeneralLinearGroup.map conj (ComplexGL.block A) =
      ComplexGL.block (fun i => GeneralLinearGroup.map conj (A i)) := by
  refine Units.ext ?_
  change (ComplexGL.block A).val.map conj = _
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [map_apply, ComplexGL.block_apply, ComplexGL.block_apply]
  split
  · rfl
  · exact map_zero _

variable (I) in
def form (B : Pairing n) : Pairing (I × n) where
  L := B.L
  Q := OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun _ => B.Q)
  isUnit := (ComplexGL.block (fun _ => B.isUnit.unit)).isUnit
  herm := by rw [IsHermitian, star, B.herm.eq]

lemma transfer_le {A C : I → GL n ℂ} {d e : I → n → ℤ}
    (h : ∀ i, push (A i).val (standardFiltration (d i)) ≤ push (C i).val (standardFiltration (e i))) :
    push (ComplexGL.block A).val (standardFiltration (Function.uncurry d)) ≤
      push (ComplexGL.block C).val (standardFiltration (Function.uncurry e)) := by
  simp only [BinarySym.framed_le_iff] at h ⊢
  rw [← map_inv, ← map_mul]
  rintro ⟨i,u⟩ ⟨j,v⟩ k
  rw [ComplexGL.block_apply]
  by_cases a : i = j
  · subst j; exact (ite_eq_left rfl).trans (@h i u v k)
  · exact ite_eq_right a

lemma transfer {A C : I → GL n ℂ} {d e : I → n → ℤ}
    (h : ∀ i, push (A i).val (standardFiltration (d i)) = push (C i).val (standardFiltration (e i))) :
    push (ComplexGL.block A).val (standardFiltration (Function.uncurry d)) =
      push (ComplexGL.block C).val (standardFiltration (Function.uncurry e)) :=
  (transfer_le (fun i => (h i).le)).antisymm (transfer_le fun i => (h i).ge)

lemma anti {B : Pairing n} {w : ℤ} {P : I → GL n ℂ} (d : I → n → ℤ)
    (h : ∀ i, Antipodal B w (push (P i).val (standardFiltration (d i)))) :
    Antipodal (form I B) w (push (ComplexGL.block P).val (standardFiltration (Function.uncurry d))) := by
  have ex i : ∃ e, ∃ T : GL n ℂ, PolarizedFlagFrame B (push (P i).val (standardFiltration (d i))) e T.val := by
    obtain ⟨e,_,f⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive (h i).1
    exact ⟨e,f.isUnit.unit,f⟩
  choose e T f using ex
  have frame : PolarizedFlagFrame (form I B)
      (push (ComplexGL.block P).val (standardFiltration (Function.uncurry d)))
      (Function.uncurry e) (ComplexGL.block T).val := {
    isUnit := (ComplexGL.block T).isUnit
    step i := (f i.1).step i.2
    push := transfer fun i => (f i).push
    diag := by
      rw [val T, star, form]
      dsimp
      rw [← OAI.Analysis.MatrixNorm.rowBlockDiagonal_mul, ← OAI.Analysis.MatrixNorm.rowBlockDiagonal_mul, ← std]
      exact congrArg _ (funext fun i => (f i).diag)
  }
  refine (antipodal_iff_conjugateFiltration_eq frame).mpr ?_
  rw [BinarySym.framed_conj, conj_block]
  refine transfer (d := fun i u => w - e i u) (fun i => ?_)
  rw [← BinarySym.framed_conj]
  exact (antipodal_iff_conjugateFiltration_eq (f i)).mp (h i)

lemma anti_times {B : Pairing n} {w : ℤ} {P : I → GL n ℂ} {d : n → ℤ}
    (h : ∀ i, Antipodal B w (push (P i).val (standardFiltration d))) (E : GL I ℂ) :
    Antipodal (form I B) w
      (push ((ComplexGL.block P).val * (E.val ⊗ₖ 1)) (standardFiltration (fun i => d i.2))) := by
  rw [push_mul, OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE
    (show IsUnit (E.val ⊗ₖ (1 : Matrix n n ℂ)) from (glTens (E, (1 : GL n ℂ))).isUnit)]
  · exact anti (fun _ => d) h
  · rintro ⟨i,u⟩ ⟨j,v⟩ k
    by_cases a : u = v
    · subst v; simp at k
    · simp [a]

end BlockForm
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
