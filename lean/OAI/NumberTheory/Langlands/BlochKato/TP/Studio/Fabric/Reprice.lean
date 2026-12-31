module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LoomTree

/-!
# Repricing on a short seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Real (exp)

def feeExtent (v : Place ℚ) : ℝ := Real.log 2 + 3 * (v.period + 1)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}
variable {t : Bed (Pole K) (Seam K) ℝ} {x y : ℕ} {e : Seam K} {l h b r s η : ℝ}

namespace Chord

theorem grantsX_nonneg (c : F.Chord) (f : F.Loom t (shortRoad K))
    (ne : x ≠ y) (he : e.Sash l h b) (v : Place ℚ)
    (pos : 0 < η) (lt : η < 1) (hs : 0 ≤ s)
    (pay : feeExtent v / η ^ 2 * b ≤ r)
    (scale : exp (-l) * s / (1 - η) ^ 2 ≤ r) :
    F.Grants {seam x y e} (tack K x (r • Pin.base v) - tack K y (s • Pin.base v)) := by
  have tree := LoomTree.edge (a := shortRoad K) (P := Pole K) ne he.nonneg he.compact he.flip.compact
  apply (tree.monic_mark f y ((Pole.pin_nonneg ..).mpr (smul_nonneg hs (Pin.base_nonneg v)))).grants
  rw [Set.pair_comm]
  refine c ne he.nonneg (lo := l) (L := Real.log 2) (by positivity) ?_ he.le v pos lt hs pay scale
  intro z hz
  exact ⟨(he.span z hz.ne').1, (he.span z hz.ne').2.trans (by linarith [he.short])⟩

theorem grantsY_nonneg (c : F.Chord) (f : F.Loom t (shortRoad K))
    (ne : x ≠ y) (he : e.Sash l h b) (v : Place ℚ)
    (pos : 0 < η) (lt : η < 1) (hs : 0 ≤ s)
    (pay : feeExtent v / η ^ 2 * (exp h * b) ≤ r)
    (scale : exp h * s / (1 - η) ^ 2 ≤ r) :
    F.Grants {seam x y e} (tack K y (r • Pin.base v) - tack K x (s • Pin.base v)) := by
  rw [← seam_turn y x e]
  exact c.grantsX_nonneg f ne.symm he.flip v pos lt hs pay (by simpa only [neg_neg] using scale)

theorem grantsX (c : F.Chord) (f : F.Loom t (shortRoad K))
    (ne : x ≠ y) (he : e.Sash l h b) (v : Place ℚ)
    (pos : 0 < η) (lt : η < 1)
    (pay : 0 < s → feeExtent v / η ^ 2 * b ≤ r)
    (scale : 0 < s → exp (-l) * s / (1 - η) ^ 2 ≤ r)
    (pay' : r < 0 → feeExtent v / η ^ 2 * (exp h * b) ≤ -s)
    (scale' : r < 0 → exp h * (-r) / (1 - η) ^ 2 ≤ -s) :
    F.Grants {seam x y e} (tack K x (r • Pin.base v) - tack K y (s • Pin.base v)) := by
  by_cases hs : 0 < s
  · exact c.grantsX_nonneg f ne he v pos lt hs.le (pay hs) (scale hs)
  by_cases hr : r < 0
  · simpa [sub_eq_add_neg, add_comm] using
      (c.grantsY_nonneg f ne he v pos lt (neg_nonneg.mpr hr.le) (pay' hr) (scale' hr))
  apply Grants.of_nonneg
  rw [sub_nonneg]
  have br := Pin.base_nonneg v
  apply le_trans (map_nonpos (tack K y) (smul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) br))
  exact (tack_nonneg ..).mpr (smul_nonneg (not_lt.mp hr) br)

theorem grantsY (c : F.Chord) (f : F.Loom t (shortRoad K))
    (ne : x ≠ y) (he : e.Sash l h b) (v : Place ℚ)
    (pos : 0 < η) (lt : η < 1)
    (pay : 0 < s → feeExtent v / η ^ 2 * (exp h * b) ≤ r)
    (scale : 0 < s → exp h * s / (1 - η) ^ 2 ≤ r)
    (pay' : r < 0 → feeExtent v / η ^ 2 * b ≤ -s)
    (scale' : r < 0 → exp (-l) * (-r) / (1 - η) ^ 2 ≤ -s) :
    F.Grants {seam x y e} (tack K y (r • Pin.base v) - tack K x (s • Pin.base v)) := by
  have w := c.grantsX f ne he v pos lt (r := -s) (s := -r)
    (by simpa using pay') (by simpa using scale') (by simpa using pay) (by simpa using scale)
  simpa [sub_eq_add_neg, add_comm] using w

end Chord

def transferFee (D : Finset (Place ℚ)) (a : ℝ) : ℝ :=
  4 * (max a 0 + ∑ v ∈ D, |feeExtent v|)

theorem transferFee_nonneg (D : Finset (Place ℚ)) (a : ℝ) : 0 ≤ transferFee D a := by
  unfold transferFee
  positivity

private theorem transferFee_big {D : Finset (Place ℚ)} {v} (hv : v ∈ D) (a) :
    4 * feeExtent v ≤ transferFee D a := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (le_abs_self _).trans
  exact (Finset.single_le_sum (fun x _ => abs_nonneg (feeExtent x)) hv).trans
    (le_add_of_nonneg_left (le_max_right ..))

private theorem transferFee_large (D : Finset (Place ℚ)) (a) : 4 * a ≤ transferFee D a := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_max_left ..).trans (le_add_of_nonneg_right (by positivity))

theorem Chord.grantsStampY (c : F.Chord) (f : F.Loom t (shortRoad K))
    (ne : x ≠ y) (he : e.Sash l h b)
    (D : Finset (Place ℚ)) {a : ℝ} (ha : 0 ≤ a)
    (pay : transferFee D a * (exp h * b) ≤ r) :
    F.Grants {seam x y e}
      (tack K y (Pixel.stamp D r) - tack K x (Pixel.stamp D (a * b))) := by
  simp only [Pixel.stamp, map_sum, ← Finset.sum_sub_distrib]
  apply Grants.sum
  intro v hv
  have hb := mul_nonneg (Real.exp_pos h).le he.thick
  apply c.grantsY_nonneg f ne he v (η := 1 / 2) (by norm_num) (by norm_num) (mul_nonneg ha he.thick)
  · rw [show feeExtent v / (1 / 2) ^ 2 = 4 * feeExtent v by ring]
    exact (mul_le_mul_of_nonneg_right (transferFee_big hv a) hb).trans pay
  · rw [show exp h * (a * b) / (1 - 1 / 2) ^ 2 = 4 * a * (exp h * b) by ring]
    exact (mul_le_mul_of_nonneg_right (transferFee_large D a) hb).trans pay

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
