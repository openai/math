module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Ramp
public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.Layer
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Ramp score and its specialization rungs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace LayerRamp

open Arith Set
variable {R : Arith} [LengthComplete R.G] {X : R.Bundle} {u : LayerRamp X}

theorem Good.unit (hu : u.Good) : Score.UnitLevels u.level where
  anti := hu.anti
  cont := by
    obtain ⟨b,h⟩ := hu.affine
    exact (show ContinuousOn (fun s : ℝ => u.mass + (s - 1/2)*b) _ from
      (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)).continuousOn).congr
      (fun s hs => h s hs)

theorem score_range (u : LayerRamp X) : u.score.InRange 0 1 :=
  Score.ofUnit_range _

theorem scale_range (u : LayerRamp X) {t} (ht : 0 ≤ t) : (u.score.scale t).InRange 0 t := by
  simpa only [mul_zero, mul_one] using u.score_range.scale ht

theorem Good.ge (hu : u.Good) {s} (hs : s ∈ Ioc (0:ℝ) 1) : u.score.ge s = u.level s :=
  hu.unit.ge hs

theorem Good.mean (hu : u.Good) : u.score.mean = u.mass := by
  obtain ⟨b,h⟩ := hu.affine
  rw [Score.mean_linear_unit u.score_range (u.mass - b/2) (-b)]
  · rw [hu.ge (by constructor <;> norm_num)]
    change R.rank (u.level _).obj = _
    rw [h _ (by constructor <;> norm_num), sub_self, zero_mul, add_zero]
  · intro s hs
    rw [hu.ge hs]
    exact (h _ (Ioc_subset_Icc_self hs)).trans (by ring)


variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {o : Y} {P : Prism X.Cut o}

theorem Good.steps (hu : u.Good) {t} (ht : 0 ≤ t) {x}
    (hx : P.Sends (u.score.scale t) x) :
    IsLUB ((fun s => P.strip 0 (s*t) (u.level s)) '' Ioc (0:ℝ) 1) x := by
  have h := hx 0
  rw [sup_eq_left.mpr (hx.bounds (u.scale_range ht)).1] at h
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    apply h.1
    refine ⟨s*t, ?_⟩
    beta_reduce
    obtain he|hp := ht.eq_or_lt
    · simp [← he]
    rw [Score.ge_scale _ hp, mul_div_cancel_right₀ _ hp.ne', hu.ge hs]
  · intro y hy
    apply h.2
    have h0 : shift o 0 ≤ y :=
      (P.le_strip 0 (1*t) (u.level 1)).trans (hy ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩)
    rintro _ ⟨b,rfl⟩
    beta_reduce
    rcases le_or_gt b 0 with hb|hb
    · rw [P.strip_le_case hb]
      exact h0
    rcases lt_or_ge t b with hbt|hbt
    · rw [(u.scale_range ht).ge_eq_bot hbt, P.strip_bot]
      exact h0
    have hp := hb.trans_le hbt
    have hs : b/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb hp, (div_le_one hp).mpr hbt⟩
    apply hy
    refine ⟨_, hs, ?_⟩
    beta_reduce
    rw [div_mul_cancel₀ _ hp.ne', Score.ge_scale _ hp, hu.ge hs]

end LayerRamp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
