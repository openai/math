module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.WarpSplit

/-! Final uniform choice order: b (horizontal margin), then w (corner width). -/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

variable {n q b w : ℕ} {K C : ℤ} {hq : 0 < q}

/-- Parameter inequalities for all thinnings and graph calculations.
K: scalar coarse bound; C: splitting bound. -/
structure Enough (n : ℕ) {q : ℕ} (hq : 0 < q) (K C : ℤ) (b w : ℕ) : Prop where
  interp : K + C ≤ b
  pair : (Warp.pair hq).threshold K C ≤ b
  full : (Warp.full hq).threshold K C ≤ b
  detect : 2 * (b + 1 + (K + C)) ≤ w
  width : (2*q : ℤ) * (b + 1) + n ≤ w

namespace Enough

lemma exists_pos (n : ℕ) (hq : 0 < q) (K C : ℤ) :
    ∃ b w : ℕ, 0 < b ∧ 0 < w ∧ Enough n hq K C b w := by
  let b := (max (max (K + C) ((Warp.pair hq).threshold K C))
    ((Warp.full hq).threshold K C)).toNat + 1
  let w := (max (2 * (b + 1 + (K + C))) (2 * q * (b + 1) + n)).toNat + 1
  refine ⟨b, w, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  constructor <;> dsimp [b, w] <;> omega

variable (h : Enough n hq K C b w)
variable {ι : Type} {m : ι → ℤ}

include h

lemma thin {n' : ℕ} (hn : n' ≤ n) : Enough n' hq K C b w :=
  ⟨h.interp, h.pair, h.full, h.detect, by have := h.width; omega⟩

lemma fits (hm : Margins b m) : Fits m n w := by
  apply hm.fits
  have := h.width
  have : (b : ℤ) + 1 ≤ (2*q : ℤ) * (b + 1) :=
    le_mul_of_one_le_left (by omega) (by omega)
  omega

lemma fits_merge {J} [Fintype J] (hm : Margins b m)
    (G : Warp J q) (hG : G.weight ≤ 2 * q) : Fits (G.merge m) n w := by
  constructor
  · simpa using G.merge_lo (h.fits hm).lo
  · intro a
    have := (G.merge_hi (fun i => (hm i).2) a).trans
      (mul_le_mul_of_nonneg_right hG (by omega))
    have := h.width
    omega

lemma fits_pair (hm : Margins b m) : Fits ((Warp.pair hq).merge m) n w :=
  h.fits_merge hm _ (by rw [Warp.pair_weight]; omega)

lemma fits_full (hm : Margins b m) : Fits ((Warp.full hq).merge m) n w :=
  h.fits_merge hm _ (by rw [Warp.full_weight])

end Enough
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
