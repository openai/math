module

import OAI.Probability.Langlands.CappedBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.SystemScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
public import OAI.CategoryTheory.Langlands.SingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Calibration implies size bounds, detection, and identity price. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open scoped Ac NNReal
open _root_.MeasureTheory
open Arith
open Tensor (Format)

open scoped ENNReal


private theorem thermal_id (d : ℝ) {m : ℝ} (hm : 0 < m) :
    thermal (ENNReal.ofReal m • Measure.dirac 0) d = ↑(d * Real.log m) := by
  by_cases e : d = 0
  · subst d
    have hc : Capped (ENNReal.ofReal m • Measure.dirac 0 : Measure ℝ) :=
      ⟨⟨by simp⟩, 0, by simp⟩
    refine WithBot.eq_of_forall_le_coe_iff fun a => ?_
    rw [zero_mul, WithBot.coe_le_coe, hc.thermal_zero_le]
    simp [Set.indicator, hm.not_ge]
  · simp [thermal, thermalZ, e, integral_smul_measure,
      ENNReal.toReal_ofReal hm.le, hm.ne']

namespace Price.Heated

variable {C : Ac.{0}} [Tensor C] {H : Type} {p : Price C H} {c d : ℝ≥0}
  {X Y : C} {f : Mor X Y} {μ : Measure ℝ} {r : ℝ}

theorem reprice {N : Type} {p : Price C (RayStar N)}
    (h : p.Heated 1 c d f μ) (hr : 0 < r) :
    (p.reprice r).Heated r c d f μ where
  capped := h.capped
  cost := by
    intro s t hst
    have hst' := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hr.le)
    rw [reprice_cost]
    change _ * p.cost (.leaf X (r⁻¹ * s) c) (.leaf Y (r⁻¹ * t) d) f = _
    rw [h.cost hst', WithBot.coe_one, one_mul, div_one, ← mul_sub, div_eq_inv_mul]

theorem size (h : p.Heated 1 c d f μ) : p.size c d f = thermal μ 0 := by
  simpa using h.cost (le_refl 0)

theorem size_le (h : p.Heated 1 c d f μ) (t : ℝ) :
    p.size c d f ≤ ↑t ↔ μ (Set.Ioi t) = 0 := by
  rw [h.size]
  exact h.capped.thermal_zero_le

end Price.Heated

namespace System.Calibration

open CategoryTheory.Langlands

variable {R : Arith} [Coherent R] [SlopeTensor R]
  {W : Set R.Place} [∀ v : W, v.val.Central] {N : Type}
  {p : System W N} (hc : p.Calibration 1)

theorem reprice {r} (hr : 0 < r) (hc : p.Calibration 1) : (p.reprice r).Calibration r where
  gen hx hy c d f := (hc.gen hx hy c d f).reprice hr
  loc := by
    intro v w _ _ hx hy c d f
    exact (hc.loc v w hx hy c d f).reprice hr

omit [SlopeTensor R] in
private theorem cost {X : R.Bundle} {a b : ℝ} (hx : X.SlopesIn a b)
    {c d : ℝ} (hc0 : 0 ≤ c) (hd : 0 ≤ d) :
    (aid X.gen).ScoreCost (X.hn.scale c) (X.hn.scale d)
      (max ((c - d)*a) ((c - d)*b)) := by
  have hb : X.hn ≤ .constant b := (X.degree.hn_le_constant_iff b).mpr hx.upper
  have ha : .constant a ≤ X.hn := by
    apply (X.degree.constant_le_hn_iff a).mpr
    intro i
    rw [Sb.rk_top]
    refine (hx.lower i).trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_right ?_ _))
    rw [← EReal.coe_le_coe_iff, Degree.coe_total]
    exact X.deg_le_d_top
  have plus : (aid X.gen).ScoreCost X.hn 0 b := by
    intro t
    rw [Mor.aid_push]
    apply (hb t).trans
    simp [Score.zero_def]
  have minus : (aid X.gen).ScoreCost 0 X.hn (-a) := by
    intro t
    rw [Mor.aid_push]
    apply le_trans _ (ha _)
    simp [Score.zero_def]
  rcases le_total c d with h|h
  · have e := (minus.scale (sub_nonneg.mpr h)).add_score (Mor.aid_scoreCost (X.hn.scale c))
    rw [Score.zero_scale, zero_add, ← Score.scale_add _ (sub_nonneg.mpr h) hc0,
      sub_add_cancel, add_zero, mul_neg, ← neg_mul, neg_sub] at e
    exact e.mono (le_max_left ..)
  · have e := (plus.scale (sub_nonneg.mpr h)).add_score (Mor.aid_scoreCost (X.hn.scale d))
    rw [Score.zero_scale, zero_add, ← Score.scale_add _ (sub_nonneg.mpr h) hd,
      sub_add_cancel, add_zero] at e
    exact e.mono (le_max_right ..)

include hc

theorem law [SingAPI R.G] [LocalSingAPI R] (h : p.Core 1) : p.Law 1 where
  toCore := h
  gen_zero := by
    intro X Y hx hy f hf
    have hp : 0 < (len R.G).rk f.1 :=
      lt_of_le_of_ne ((len R.G).rk_nonneg _) (fun e => hf (Subtype.ext
        ((Measured.faithful (C := R.G)).rk_eq_zero.mp e.symm)))
    erw [(hc.gen hx hy 0 0 f).size, NNReal.coe_zero, Score.scale_zero,
      Score.scale_zero, Score.zero_def, Score.zero_def, singLaw_const,
      sub_zero, thermal_id _ hp, zero_mul, WithBot.coe_zero]
  palette hx c d := by
    erw [one_mul, (hc.gen hx.boundedSlopes hx.boundedSlopes c d _).size_le, singLaw_ceiling_iff]
    exact cost hx c.prop d.prop
  size_le := by
    intro v w X Y hx hy f b hf c d
    rw [one_mul, (hc.loc v w hx hy c d f).size_le]
    exact v.val.singLaw_ceiling _ hf
  wire := by
    intro v w X hx hpos s t hst c d
    rw [(hc.loc v w hx hx c d _).cost hst, Place.singLaw_aid, div_one, WithBot.coe_one, one_mul]
    exact thermal_id _ hpos
  seeks v w a f e hpos := by
    intro he
    have hx := (h.loc v w).good_unit
    have hc0 := (hc.loc v w hx hx 0 0 a).size_le (-1)
    rw [(h.loc v w).toLaw.size_scalar, he] at hc0
    have eqn := (v.val.singCall_eq_zero_iff _ _ _).mpr (hc0.mp bot_le)
    rw [v.val.singCall_win_eq _ _ 0 f, zero_sub, neg_neg] at eqn
    · exact hpos.ne' eqn
    · simpa [IsoA.refl] using e.symm

theorem hasPrices [Nontrivial N] [SingAPI R.G] [LocalSingAPI R]
    (h : p.Core 1) : HasPrices W N :=
  fun r hr => ⟨p.reprice r, (hc.law h).reprice hr, hc.reprice hr⟩

end System.Calibration

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
