module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Oblique
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Transverse bearing space and first-order response -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Skew Ink
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]


abbrev Response (R : Spectrum ι) := Mat ι →ₗ[ℝ] R.M.Space

namespace Response

variable (ι) in
abbrev Index := Fin (Module.finrank ℝ (Mat ι))

variable (ι) in
abbrev basis : OrthonormalBasis (Index ι) ℝ (Mat ι) :=
  stdOrthonormalBasis ℝ _

abbrev Array (R : Spectrum ι) := PiLp 2 (fun _ : Index ι => R.M.Space)

variable {R : Spectrum ι}

def array : Response R →ₗ[ℝ] Array R where
  toFun L := WithLp.toLp 2 (fun i => L (basis ι i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hsSq (D : Response R) := ‖array D‖^2

def pair (D C : Response R) := ⟪array C,array D⟫

lemma pair_sum (D C : Response R) :
    D.pair C = ∑ i, ⟪C (basis ι i), D (basis ι i)⟫ := by
  rw [pair,PiLp.inner_apply]
  rfl

lemma hsSq_sum (D : Response R) :
    D.hsSq = ∑ i, ‖D (basis ι i)‖^2 := by
  rw [hsSq, ← real_inner_self_eq_norm_sq, ← pair, pair_sum]
  simp only [real_inner_self_eq_norm_sq]

lemma hsSq_nonneg (D : Response R) : 0 ≤ D.hsSq := sq_nonneg _

lemma pair_sq_le (D C : Response R) : D.pair C ^ 2 ≤ C.hsSq * D.hsSq := by
  rw [pair, ← sq_abs,hsSq,hsSq,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) _

lemma hsSq_shift (D C : Response R) (t : ℝ) :
    hsSq (D + t • C) = D.hsSq + 2*t*D.pair C + t^2*C.hsSq := by
  rw [hsSq,map_add,map_smul,norm_add_sq_real, real_inner_comm,real_inner_smul_left,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,pair,hsSq,hsSq]
  ring

end Response

/-- §55 Taylor estimate (tile tests), with common limit procedure. -/
def FirstOrder {R : Spectrum ι} {K : ℝ} {I : Type} (l : Filter I) (z : I → Shot R K)
    (s r : ℝ) (D : Response R) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ f, R.Tile f →
    ∃ A, ∀ X, ‖J X‖^2 ≤ e →
      Upper l (fun n => |(z n).pulse f ((z n).ob s r (Skew.point X)) -
        ⟪R.M.vec f,D X⟫|) (A * ‖J X‖^2)

end OAI.NumberTheory.Langlands.BlochKato.SR
