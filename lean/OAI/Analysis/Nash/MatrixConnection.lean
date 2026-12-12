module

public import OAI.Analysis.MatrixConnection
public import OAI.Analysis.Nash.Matrix
public import OAI.Analysis.Nash.Theory

/-! # Derivations of Nash matrices

The chain rule for Nash germs identifies the discrepancy of a comparison
matrix with the ordinary derivative of its comparison with a Nash matrix.
-/

public section

namespace OAI.Analysis.Nash

open Matrix MatrixConnection
open scoped Matrix.Norms.Elementwise

variable [NashTheory] {ι κ m n : Type} [Fintype ι] [Fintype κ] [Fintype m] [Fintype n]
  {x : ι → ℂ}

lemma NashAt.derivation_pi {f : (ι → ℂ) → κ → ℂ}
    (hf : NashAt x f) (D : Derivation ℚ ℂ ℂ) :
    D ∘ f x = fderiv ℂ f x (D ∘ x) := by
  funext i
  have := (hf.apply i).derivation_apply D
  rw [_root_.fderiv_apply hf.differentiableAt] at this
  exact this

lemma NashAt.derivation_matrix {f : (ι → ℂ) → Matrix m n ℂ}
    (hf : NashAt x f) (D : Derivation ℚ ℂ ℂ) :
    (f x).map D = fderiv ℂ f x (D ∘ x) := by
  ext i j
  rw [← fderiv_fun_matrix_entry_apply hf.differentiableAt]
  exact (hf.entries i j).derivation_apply D

variable [DecidableEq n] {c σ : (ι → ℂ) → Matrix n n ℂ}

lemma discrepancy_eq_fderiv
    (hc : AnalyticAt ℂ c x) (hu : IsUnit (c x)) (hs : NashAt x σ)
    (he : σ x = c x) (D : Derivation ℚ ℂ ℂ) :
    discrepancy x c D = fderiv ℂ (fun y => (c y)⁻¹ * σ y) x (D ∘ x) :=
  discrepancy_eq_fderiv_of_chain hc.differentiableAt hu hs.differentiableAt he D
    (hs.derivation_matrix D)

end OAI.Analysis.Nash
