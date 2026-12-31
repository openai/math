module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.RampPrism
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.Score.Layer
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Sweeping the whole ramp -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Mixed Arith

variable {p : Nat.Primes} {a : Params p} {R : Arith}

namespace Sweep
variable (q : Sweep a)

abbrev Index := Set.Icc 0 q.T

variable [Full R] (s : Spindle R) (k : ℤ)

/-- Whole score at height H. -/
def crown (H : ℝ) := (q.bulk s k).score.scale (q.T * H)

/-- Slices. -/
def band (H : ℝ) (t : q.Index) := (q.layer s k t).score.scale (t * H)

variable {H : ℝ} (hH : 0 ≤ H)
include hH

lemma crown_range : (q.crown s k H).InRange 0 (q.T * H) :=
  LayerRamp.scale_range _ (mul_nonneg q.pos.le hH)

lemma band_range (t : q.Index) : (q.band s k H t).InRange 0 (t * H) :=
  LayerRamp.scale_range _ (mul_nonneg t.2.1 hH)

omit hH
variable {s} {A} (hs : s.Valid A Set.univ 1) {z : ℝ}
include hs

lemma bulk_unit : Score.UnitLevels (q.bulk s k).level where
  anti _ _ _ _ l := q.mono hs (q.whole_anti k (mul_le_mul_of_nonneg_right l q.pos.le))
  cont :=
    (q.density_continuous.comp
      (continuous_id.mul continuous_const)).continuousOn.congr
        (fun _ hr => q.whole_rank hs k (mul_nonneg hr.1 q.pos.le))

lemma bulk_ge {r} (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    (q.bulk s k).score.ge r = q.slot s (q.whole k (r * q.T)) :=
  (q.bulk_unit k hs).ge hr

/-- Positive levels of the whole score. -/
lemma crown_ge (hz : z ∈ Set.Ioc 0 (q.T * H)) :
    (q.crown s k H).ge z = q.slot s (q.whole k (z / H)) := by
  have ht := hz.1.trans_le hz.2
  rw [crown, Score.ge_scale _ ht, q.bulk_ge k hs ⟨div_pos hz.1 ht, (div_le_one ht).mpr hz.2⟩,
    mul_comm q.T H, div_mul_eq_div_div, div_mul_cancel₀ _ q.pos.ne']

lemma band_ge {t : q.Index} (hz : z ∈ Set.Ioc 0 (t * H)) :
    (q.band s k H t).ge z = q.slot s (q.slice k t (z / H)) := by
  have ht := hz.1.trans_le hz.2
  rw [band, Score.ge_scale _ ht,
    (q.layer_good hs k t).ge ⟨div_pos hz.1 ht,(div_le_one ht).mpr hz.2⟩,
    layer_level, mul_comm (t:ℝ) H, div_mul_eq_div_div, div_mul_cancel₀ _ (left_ne_zero_of_mul ht.ne')]

include hH

lemma band_le (t) : q.band s k H t ≤ q.crown s k H := by
  intro z
  rcases le_or_gt z 0 with lo|lo
  · rw [(q.crown_range s k hH).ge_eq_top lo]; exact le_top
  rcases lt_or_ge (t * H) z with hi|hi
  · rw [(q.band_range s k hH t).ge_eq_bot hi]; exact bot_le
  have hh := hi.trans (mul_le_mul_of_nonneg_right t.2.2 hH)
  have hp : 0 < H := pos_of_mul_pos_right (lo.trans_le hh) q.pos.le
  rw [q.crown_ge k hs ⟨lo,hh⟩, q.band_ge k hs ⟨lo,hi⟩]
  exact q.mono hs (q.slice_le_whole k ((div_le_iff₀ hp).mpr hi))

lemma band_covers (z) :
    ∃ t, (q.crown s k H).ge z ≤ (q.band s k H t).ge z := by
  let T : q.Index := ⟨q.T,q.pos.le,le_rfl⟩
  rcases le_or_gt z 0 with lo|lo
  · exact ⟨T, by rw [(q.band_range s k hH T).ge_eq_top lo]; exact le_top⟩
  rcases lt_or_ge (q.T * H) z with hi|hi
  · exact ⟨T, by rw [(q.crown_range s k hH).ge_eq_bot hi]; exact bot_le⟩
  have hp := pos_of_mul_pos_right (lo.trans_le hi) q.pos.le
  refine ⟨⟨z / H, (div_pos lo hp).le, (div_le_iff₀ hp).mpr hi⟩,?_⟩
  rw [q.crown_ge k hs ⟨lo,hi⟩, q.band_ge k hs ⟨lo,(div_mul_cancel₀ z hp.ne').ge⟩]
  simp only [q.slice_end k (div_pos lo hp), le_refl]

lemma band_dom {u t : q.Index} (l : (u:ℝ) ≤ t) {d : ℝ} (hd : (t - (u:ℝ)) * H ≤ d) :
    q.band s k H t ≤ (q.band s k H u).addConst d := by
  have dp : 0 ≤ d := (mul_nonneg (sub_nonneg.mpr l) hH).trans hd
  intro z
  rw [Score.ge_addConst]
  rcases le_or_gt (z - d) 0 with lo|lo
  · rw [(q.band_range s k hH u).ge_eq_top lo]; exact le_top
  rcases lt_or_ge (t * H) z with hi|hi
  · rw [(q.band_range s k hH t).ge_eq_bot hi]; exact bot_le
  have hh : z - d ≤ u * H := by linarith
  have up := pos_of_mul_pos_left (lo.trans_le hh) hH
  rw [q.band_ge k hs ⟨lo.trans_le (sub_le_self _ dp),hi⟩, q.band_ge k hs ⟨lo,hh⟩]
  exact q.mono hs (q.slice_anti k up l (div_le_div_of_nonneg_right (sub_le_self _ dp) hH))

omit hH hs

open _root_.MeasureTheory

def weight := q.T * ∫ r in Set.Ioc (0:ℝ) 1, q.density (r * q.T)

include hH hs

lemma mean : (q.crown s k H).mean = q.weight * H := by
  have e (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
      rk ((q.bulk s k).score.ge r) = q.density (r * q.T) := by
    rw [q.bulk_ge k hs hr]
    exact q.whole_rank hs k (mul_nonneg hr.1.le q.pos.le)
  rw [crown, Score.mean_scale _ (mul_nonneg q.pos.le hH),
    Score.layer (LayerRamp.score_range _), setIntegral_congr_fun measurableSet_Ioc e, weight]
  ring

omit hH

/-- With cap past the last bend: all positive levels (even at the zero tail). -/
lemma crown_ge_all (pH : 0 < H) (hz : 0 < z) (h₁ : 1 ≤ q.γ * q.T)
    (h₂ : q.b.r.a ≤ q.b.r.b * q.T) :
    (q.crown s k H).ge z = q.slot s (q.whole k (z / H)) := by
  rcases le_or_gt z (q.T * H) with h|h
  · exact q.crown_ge k hs ⟨hz,h⟩
  have l := ((lt_div_iff₀ pH).mpr h).le
  have a0 := h₁.trans (mul_le_mul_of_nonneg_left l q.nonneg)
  have g0 := h₂.trans (mul_le_mul_of_nonneg_left l q.fits.fits.slope.le)
  rw [(q.crown_range s k pH.le).ge_eq_bot h]
  apply eq_of_le_of_rk_ge bot_le
  change R.rank _ ≤ R.rank _
  rw [q.whole_rank hs k (div_nonneg hz.le pH.le), density,
    max_eq_right (sub_nonpos.mpr a0), max_eq_right (sub_nonpos.mpr g0),
    zero_mul, zero_mul, zero_add]
  exact R.rank_nonneg _

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
