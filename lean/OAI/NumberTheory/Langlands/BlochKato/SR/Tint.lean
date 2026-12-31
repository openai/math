module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRWindow
import OAI.NumberTheory.Langlands.BlochKato.SR.Cold
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Adjusting window frames -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology ComplexOrder
open Ink _root_.Matrix

lemma Ink.cols {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : E → Matrix ι κ ℂ} {b : E → Matrix ι ξ ℂ} (ha : Cg x a) (hb : Cg x b) :
    Cg x (fun y => fromCols (a y) (b y)) := by
  let p : Matrix ι κ ℂ × Matrix ι ξ ℂ →ₗ[ℝ] Matrix ι (κ ⊕ ξ) ℂ :=
    { toFun := fun m => fromCols m.1 m.2
      map_add' := by intros; ext i (j|j) <;> rfl
      map_smul' := by intros; ext i (j|j) <;> rfl }
  exact p.toContinuousLinearMap.contDiff.contDiffAt.comp x (ha.prodMk hb)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma rect_add (s s' r r' : ℝ) :
    (rect (s+s') (r+r') : MainCov ι) =
      window (ι := ι) s r • (rect s' r' : MainCov ι) := by
  rw [rect_split, rect_split, window, Cov.prod_smul_prod, Cov.scaling_smul,
    Cov.scaling_smul, ← Cov.scale_add, ← Cov.scale_add]
  ring_nf

def tint (b : ℝ) (h : Hue ι) : Matrix ι (PairIx ι) ℂ :=
  fromCols (vol (-h.1) • h.2) (b • 1)

lemma Ink.tint_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {b : E → ℝ} {h : E → Hue ι} (hb : Cg x b) (hh : Cg x h) :
    Cg x (fun y => tint (b y) (h y)) :=
  cols ((hh.fst.neg.div_const 2).exp.smul hh.snd) (hb.smul contDiffAt_const)

lemma rank_tint {b : ℝ} (hb : b ≠ 0) (h : Hue ι) :
    (tint b h).rank = Fintype.card ι := by
  rw [← rank_conjTranspose, tint, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  apply Cold.rank_extend_bot
  rw [rank_conjTranspose, (Cov.sameRows_smul 1 hb).rank_eq, rank_one]

lemma heated_frame (R : Spectrum ι) (P : MainCov ι) (s r u t : ℝ) (z : R.Time) :
    R.heated (window (ι := ι) s r • P) s r t (R.shift u * z) =
      Cov.hot P (tint (vol (s-r+u)) (R.hue z)) t := by
  rw [Spectrum.heated, Cov.hot_smul, inv_smul_smul]
  have e : R.mainRow (R.shift u * z) * (window (ι := ι) s r : Mat (PairIx ι)) =
      vol (-s-u) • tint (vol (s-r+u)) (R.hue z) := by
    have sc (x : ℝ) (A B : Mat ι) : x • fromCols A B = fromCols (x • A) (x • B) := by
      ext i (j|j) <;> rfl
    rw [Spectrum.mainRow, window, Cov.Frame.coe_prod, fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.mul_zero, zero_add, Matrix.one_mul,
      Cov.coe_scaling, Cov.coe_scaling, tint, sc, smul_smul, smul_smul,
      ← vol_add, ← vol_add, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    change fromCols ((vol (-s) * (vol (u+z.1.toAdd))⁻¹) • R.U (1*z.2)) (vol (-r) • 1) =
      fromCols (vol (-s-u + -z.1.toAdd) • R.U z.2) _
    rw [one_mul, ← vol_neg, ← vol_add]
    ring_nf
  rw [e]
  exact (Cov.sameRows_smul _ (vol_pos _).ne').hot_eq _ _

end OAI.NumberTheory.Langlands.BlochKato.SR
