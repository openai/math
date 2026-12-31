module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Echo

/-!
# Pair offset for ordinary wind
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
variable {F : Fabric R (Paint K)} {x y : ℕ} {e : Seam K}

variable {f : Seam K} {t : ℝ} {L : GField}

omit [MeasurableSpace K] [BorelSpace K]

def Offset (e f : Seam K) (t : ℝ) : Prop :=
  ∀ z w : TimeGroup K, e z ≠ 0 → f w ≠ 0 → |z.1.toAdd - w.1.toAdd - t| ≤ 2

lemma Offset.piece (h : Offset e f t) (σ τ : L.G) :
    Offset (e.piece L σ) (f.piece L τ) t := by
  intro z w he hf
  apply h z w
  · rw [Seam.piece_apply] at he; split at he <;> simp_all
  · rw [Seam.piece_apply] at hf; split at hf <;> simp_all

omit [GalCompact K] in
lemma Offset.flip (h : Offset e f t) : Offset f.flip e.flip t := by
  intro z w hf he
  rw [Seam.flip_apply, mul_ne_zero_iff] at hf he
  have H := h w⁻¹ z⁻¹ he.2 hf.2
  change |-w.1.toAdd - (-z.1.toAdd) - t| ≤ 2 at H
  rw [neg_sub_neg] at H
  exact H
