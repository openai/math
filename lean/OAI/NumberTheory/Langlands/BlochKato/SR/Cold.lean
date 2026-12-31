module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Ink.Ink
public import OAI.Probability.Langlands.Cov.HotFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Algebra of pulses -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open scoped ComplexOrder
open _root_.Matrix

variable {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]

namespace Ink

variable [DecidableEq ι] [DecidableEq ξ]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {f : E → Cov.Point ι} {t : E → ℝ}

theorem cold (hf : InkAt x f)
    {b : E → Matrix ι ξ ℂ} (hb : Cg x b)
    (h : ∀ y, (b y).rank = Fintype.card ξ) (ht : Cg x t) :
    InkAt x (fun y => Cov.cold (f y) (b y) (t y)) := by
  have k := Cov.contDiffAt_inv hf
  have d : IsUnit ((b x)ᴴ * (f x)⁻¹.val * b x) := by
    have r : (b x)ᴴ.rank = Fintype.card ξ := by simp [rank_conjTranspose,h]
    simpa using ((f x)⁻¹.posDef.mul_mul_conjTranspose_same
      (Cov.rank_iff_vecMul_injective.mp r)).isUnit
  have v := inv (mm (mm (ct hb) k) hb) d
  have s : Cg x (fun y => Real.exp (2*t y)-1) :=
    (contDiffAt_const.mul ht).exp.sub contDiffAt_const
  unfold InkAt
  simp_rw [fun y => Cov.cold_formula _ _ (h y)]
  exact hf.add (s.smul (mm (mm hb v) (ct hb)))

theorem hot (hf : InkAt x f)
    {b : E → Matrix ξ ι ℂ} (hb : Cg x b)
    (h : ∀ y, (b y).rank = Fintype.card ξ) (ht : Cg x t) :
    InkAt x (fun y => Cov.hot (f y) (b y) (t y)) := by
  have d := Cov.contDiffAt_inv
    (cold (Cov.contDiffAt_inv hf) (ct hb) (by simp [rank_conjTranspose,h]) ht)
  simpa only [← Cov.inv_hot, inv_inv] using d

end Ink

namespace Cold

lemma rank_extend_top {b : Matrix ι ξ ℂ} (h : b.rank = Fintype.card ξ) (c : Matrix κ ξ ℂ) :
    (fromRows b c).rank = Fintype.card ξ := by
  classical
  apply le_antisymm (rank_le_card_width _)
  have e : fromCols 1 0 * fromRows b c = b := by simp [fromCols_mul_fromRows]
  exact h.ge.trans ((congrArg Matrix.rank e).ge.trans (Matrix.rank_mul_le_right _ _))

lemma rank_extend_bot {c : Matrix κ ξ ℂ} (h : c.rank = Fintype.card ξ) (b : Matrix ι ξ ℂ) :
    (fromRows b c).rank = Fintype.card ξ := by
  classical
  apply le_antisymm (rank_le_card_width _)
  have e : fromCols 0 1 * fromRows b c = c := by simp [fromCols_mul_fromRows]
  exact h.ge.trans ((congrArg Matrix.rank e).ge.trans (Matrix.rank_mul_le_right _ _))

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ξ]
variable (P : Cov.Point ι) (Q : Cov.Point κ)

lemma left {b : Matrix ι ξ ℂ} (h : b.rank = Fintype.card ξ) (t) :
    Cov.cold (P.prod Q) (fromRows b 0) t = (Cov.cold P b t).prod Q := by
  apply Cov.Point.ext
  rw [Cov.cold_formula _ _ (rank_extend_top h _), ← Cov.Point.val_inv, Cov.inv_prod,
    Cov.Point.val_prod, Cov.Point.val_prod, Cov.Point.val_prod, Cov.cold_formula _ _ h]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, fromRows_mul, fromRows_mul_fromCols]
  simp [fromBlocks_smul, fromBlocks_add]

lemma right {b : Matrix κ ξ ℂ} (h : b.rank = Fintype.card ξ) (t) :
    Cov.cold (P.prod Q) (fromRows 0 b) t = P.prod (Cov.cold Q b t) := by
  apply Cov.Point.ext
  rw [Cov.cold_formula _ _ (rank_extend_bot h _), ← Cov.Point.val_inv, Cov.inv_prod,
    Cov.Point.val_prod, Cov.Point.val_prod, Cov.Point.val_prod, Cov.cold_formula _ _ h]
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, fromRows_mul, fromRows_mul_fromCols]
  simp [fromBlocks_smul, fromBlocks_add]

lemma id (t) : Cov.cold P (1 : Matrix ι ι ℂ) t = Cov.scale t P := by
  apply Cov.Point.ext
  rw [Cov.cold_formula _ _ Matrix.rank_one, ← Cov.Point.val_inv, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, ← Cov.Point.val_inv, inv_inv, Cov.val_scale]
  simp [sub_smul]

lemma transport (F : Cov.Frame ι) (B : Matrix ι ξ ℂ)
    (G : Cov.Frame ξ) (e : (↑F⁻¹ : Matrix ι ι ℂ) * B = B * (G : Matrix ξ ξ ℂ)) (t) :
    Cov.cold (F • P) B t = F • Cov.cold P B t := by
  have h : Cov.SameRows (B * (G : Matrix ξ ξ ℂ))ᴴ Bᴴ := by
    refine Cov.sameRows_iff.mpr ⟨⟨_, conjTranspose_mul ..⟩,
      ⟨(↑G⁻¹ : Matrix ξ ξ ℂ)ᴴ, ?_⟩⟩
    rw [← conjTranspose_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [Cov.cold_smul, ← Matrix.coe_units_inv, e, Cov.cold, Cov.cold, h.hot_eq]

end Cold
end OAI.NumberTheory.Langlands.BlochKato.SR
