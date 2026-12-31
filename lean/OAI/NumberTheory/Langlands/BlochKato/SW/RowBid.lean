module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Cut

/-!
# Row bids

A standard row bid and a probe bid, and their pairings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

namespace RowBid

open Probability.Langlands

variable {ι m : Type} [Fintype ι]

/-- Main or relay bid. U is a row normalized to hear the actual σ,
not an isometric row (Gram u⁻¹). -/
def main (U : Matrix ι m ℂ) (u d : ℝ) : Herm m :=
  .mk ((d * u) • (Uᴴ * U)) (by rw [IsHermitian]; simp)

/-- Probe bid. Hypothesis explicit to ensure Hermitian. -/
def probe (U V : Matrix ι m ℂ) (Q R : Matrix ι ι ℂ) (hR : R.IsHermitian) : Herm m :=
  .mk (cut Vᴴ R Vᴴ - (cut Uᴴ Q Vᴴ + (cut Uᴴ Q Vᴴ)ᴴ)) (by
    simp [IsHermitian, hR.eq, add_comm])

variable [Fintype m] (U V : Matrix ι m ℂ) (Q R : Matrix ι ι ℂ)
  (hR : R.IsHermitian) (u d : ℝ)

lemma main_pair (Y : Herm m) :
    ⟪main U u d, Y⟫ = d * u * tr (cut U Y.val U) := by
  rw [inner_tr, main, Herm.val_mk, Matrix.smul_mul, tr_smul, Matrix.mul_assoc, tr_swap, cut]

private lemma adj_tr (X : Matrix m m ℂ) (Y : Herm m) :
    tr (Xᴴ * Y.val) = tr (X * Y.val) := by
  rw [tr_swap, ← tr_adj]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Herm.conjTranspose_val]

lemma probe_pair (Y : Herm m) :
    ⟪probe U V Q R hR, Y⟫ =
      tr (R * cut V Y.val V) - 2 * tr (Q * cut V Y.val U) := by
  rw [inner_tr, probe, Herm.val_mk, Matrix.sub_mul, Matrix.add_mul,
    tr_sub, tr_add, adj_tr, ← two_mul, tr_cut_mul, tr_cut_mul]
  simp

private lemma main_cut (A B : Matrix ι m ℂ) :
    cut A (main U u d).val B =
      (d * u) • ((A * Uᴴ) * (B * Uᴴ)ᴴ) := by
  simp [main, cut, Matrix.mul_assoc]

lemma orth (v t) (h : U * Vᴴ = 0) :
    ⟪main U u d, main V v t⟫ = 0 := by
  rw [main_pair, main_cut, h]
  simp

lemma separated (X : Matrix ι m ℂ) (h : U * Xᴴ = 0 ∨ V * Xᴴ = 0)
    (k : V * Xᴴ = 0 ∨ R = 0 ∨ d = 0) :
    ⟪probe U V Q R hR, main X u d⟫ = 0 := by
  rw [probe_pair, main_cut, main_cut]
  rcases k with k|k|k
  · simp [k]
  · rcases h with h|h <;> simp [h,k]
  · simp [k]

variable [DecidableEq ι]

lemma cost (hu : u ≠ 0) (h : U * Uᴴ = u⁻¹ • 1) :
    ⟪main U u d, main U u d⟫ = d^2 * Fintype.card ι := by
  rw [main_pair, main_cut, h]
  simp
  field_simp

lemma probe_cost (v) (h : U * Uᴴ = u⁻¹ • 1) (k : V * Vᴴ = v⁻¹ • 1)
    (l : U * Vᴴ = 0) :
    ⟪probe U V Q R hR, probe U V Q R hR⟫ = probeFee Q R u v := by
  have e : V * Uᴴ = 0 := by simpa using congrArg conjTranspose l
  rw [probe_pair, probe, Herm.val_mk]
  simp only [cut_sub_mid, cut_add_mid, cut_adj, cut_cut, h, k, l, e]
  have rr : tr (R * R) = ‖R‖^2 := by simpa only [hR.eq] using tr_right_adj R
  simp [cut, tr_right_adj, rr]
  unfold probeFee
  ring

end RowBid

end OAI.NumberTheory.Langlands.BlochKato.SW
