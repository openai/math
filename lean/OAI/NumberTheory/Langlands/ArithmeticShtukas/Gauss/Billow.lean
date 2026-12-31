module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

/-! Energy bound for transfer -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open LatticeModifications EN Real

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K}
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

def debris (m : Micro) := √(1212*m.soot)

lemma debris_pos (m : Micro) : 0 < debris m :=
  sqrt_pos.mpr (mul_pos (by norm_num) m.soot_pos)

variable {h : Chassis c} {m : Micro} {l : m.Leaf}

def laps (m : Micro) (t : ℝ) : ℝ := m.M^2 * (m.peak⁻¹ * t)

def tempo (x : Chip) (m : Micro) (l : m.Leaf) (t : ℝ) : ℝ :=
  x.leafAmp m l * laps m t

lemma tempo_pos (x : Chip) (m : Micro) (l : m.Leaf) {t : ℝ} (ht : 0 < t) :
    0 < tempo x m l t := by
  unfold tempo laps
  positivity

def fee (x : Chip) (t : ℝ) (r : h.Row m l) :=
  1212*m.soot*(tempo x m l t)^2*(h.rate x m l r).val

lemma fee_total {x : Chip} {v : Vibe R G h m l}
    (hv : v.Taut x) (hs : ∀ r, 1 ≤ (v.row r).variance) (t : ℝ) :
    ∑ r : h.Row m l, fee x t r ≤ (debris m*t)^2 := by
  let d := 1212*m.soot*(laps m t)^2
  have sn := m.soot_pos
  have hd : 0 ≤ d := by unfold d; positivity
  calc
    _ ≤ d * (v.rowPart x).variance := by
      rw [Vibe.rowPart_variance, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      have hr := (h.rate x m l r).property.le
      rw [Vibe.rowBeam_variance]
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hr (hs r)) (sq_nonneg (x.leafAmp m l))) hd using 1
      unfold fee tempo d
      ring
    _ ≤ d * (v.leaf x).variance := by
      rw [Vibe.leaf_variance]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (RayBeam.variance_nonneg ..)) hd
    _ = _ := by
      rw [hv]
      unfold d laps debris Micro.peak
      rw [mul_pow _ t, sq_sqrt (by positivity)]
      field_simp

lemma debris_song {t : ℝ} {u : ℝ} (hf : Resonant m) (w : PosReal)
    (hu : 0 ≤ u) (err : u ≤ 5*m.soot*t*√w) :
    u^2 ≤ 1212*m.soot*t^2*w.val := by
  refine le_trans (pow_le_pow_left₀ hu err 2) ?_
  rw [mul_pow,sq_sqrt w.property.le,mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) w.property.le
  have h : 25*m.soot ≤ 1212 := by linarith only [hf.small]
  nlinarith only [mul_le_mul_of_nonneg_right h m.soot_pos.le]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
